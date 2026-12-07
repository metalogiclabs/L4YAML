import OriginalSequenceMapFrames
import OriginalSequencePush
import CompletedOwnerFamily
import RebuiltNestedFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.Serialization.SerializationWellFormed
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace SequenceMapQuestionExecuted
open RebuiltNestedFixture (result_default_eq)
def input (nested landed : Bool) : String :=
  if nested then if landed then "?\n  ?\n  - ? a\n    : b\n  - ? c\n    : d\n  : e\n: f\n" else "? ? - ? a\n      : b\n    - ? c\n      : d\n  : e\n: f\n"
  else if landed then "?\n- ? a\n  : b\n- ? c\n  : d\n: e\n" else "? - ? a\n    : b\n  - ? c\n    : d\n: e\n"
def start (n b : Bool) : SurfPos := ⟨(input n b).toList,0⟩
def seed (n b : Bool) := scanSeed (input n b)
lemma firstFound (n b : Bool) : (scanNextToken_preprocess (seed n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def first (n b : Bool) := (scanNextToken_preprocess (seed n b)).toOption.join.getD (seed n b,'?')
lemma firstChar (n b : Bool) : (first n b).2 = '?' := by cases n <;> cases b <;> native_decide
lemma firstWalk (n b : Bool) : scanNextToken_preprocess (seed n b) = .ok (some ((first n b).1,'?')) := by
  have h := result_default_eq (scanNextToken_preprocess (seed n b)) (firstFound n b) (seed n b,'?')
  change scanNextToken_preprocess (seed n b) = .ok (some ((first n b).1,(first n b).2)) at h
  rwa [firstChar] at h
lemma rootFound (n b : Bool) : (scanNextToken (seed n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def root (n b : Bool) := (scanNextToken (seed n b)).toOption.join.getD (seed n b)
lemma rootStep (n b : Bool) : scanNextToken (seed n b) = .ok (some (root n b)) := result_default_eq _ (rootFound n b) (seed n b)
lemma rootFlags (n b : Bool) : (first n b).1.inFlow = false ∧ isKeyCandidate
    (if (first n b).1.allowDirectives then {(first n b).1 with allowDirectives := false,documentEverStarted := true} else (first n b).1) = true := by
  cases n <;> cases b <;> native_decide
lemma rootRaw (n b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (first n b).1.allowDirectives then {(first n b).1 with allowDirectives := false,documentEverStarted := true} else (first n b).1)
    '?' = .ok (some (root n b)) := question_dispatch_of_next (firstWalk n b) (rootFlags n b).1 (rootFlags n b).2 (rootStep n b)
lemma rootOrigins (n b : Bool) : QuestionTraceOrigins (start n b) [] (root n b) :=
  seed_question_trace_origins (input n b) (firstWalk n b) (rootRaw n b) (rootStep n b)
lemma rootBundle (n b : Bool) : ScanBundle (root n b) := (scanSeed_depth0 (input n b)).2.2.2.step (rootStep n b)
lemma innerPrepFound (b : Bool) : (scanNextToken_preprocess (root true b)).toOption.join.isSome := by cases b <;> native_decide
def innerPrepPair (b : Bool) := (scanNextToken_preprocess (root true b)).toOption.join.getD (seed true b,'?')
abbrev innerPrep (b : Bool) := (innerPrepPair b).1
lemma innerChar (b : Bool) : (innerPrepPair b).2 = '?' := by cases b <;> native_decide
lemma innerWalk (b : Bool) : scanNextToken_preprocess (root true b) = .ok (some (innerPrep b,'?')) := by
  have h := result_default_eq (scanNextToken_preprocess (root true b)) (innerPrepFound b) (seed true b,'?')
  change scanNextToken_preprocess (root true b) = .ok (some (innerPrep b,(innerPrepPair b).2)) at h
  rwa [innerChar] at h
lemma innerFound (b : Bool) : (scanNextToken (root true b)).toOption.join.isSome := by cases b <;> native_decide
def middle (b : Bool) := (scanNextToken (root true b)).toOption.join.getD (seed true b)
lemma innerStep (b : Bool) : scanNextToken (root true b) = .ok (some (middle b)) := result_default_eq _ (innerFound b) (seed true b)
lemma innerFlags (b : Bool) : (innerPrep b).inFlow = false ∧ (root true b).currentIndent < ((innerPrep b).col : Int) := by cases b <;> native_decide
lemma innerRaw (b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (innerPrep b).allowDirectives then {innerPrep b with allowDirectives := false,documentEverStarted := true} else innerPrep b)
    '?' = .ok (some (middle b)) := by apply RebuiltNestedFixture.ok_of_toOption; cases b <;> native_decide
abbrev active (n b : Bool) := if n then middle b else root false b
lemma activeOrigins (n b : Bool) : QuestionTraceOrigins (start n b) [] (active n b) := by
  cases n with
  | false => exact rootOrigins false b
  | true => exact (rootOrigins true b).actual_question_push (rootBundle true b) (innerWalk b) (innerFlags b).1 (innerRaw b) (innerFlags b).2
lemma activeBundle (n b : Bool) : ScanBundle (active n b) := by
  cases n with
  | false => exact rootBundle false b
  | true => exact (rootBundle true b).step (innerStep b)
lemma dashPrepFound (n b : Bool) : (scanNextToken_preprocess (active n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def dashPrepPair (n b : Bool) := (scanNextToken_preprocess (active n b)).toOption.join.getD (seed n b,'-')
abbrev dashPrep (n b : Bool) := (dashPrepPair n b).1
lemma dashChar (n b : Bool) : (dashPrepPair n b).2 = '-' := by cases n <;> cases b <;> native_decide
lemma dashWalk (n b : Bool) : scanNextToken_preprocess (active n b) = .ok (some (dashPrep n b,'-')) := by
  have h := result_default_eq (scanNextToken_preprocess (active n b)) (dashPrepFound n b) (seed n b,'-')
  change scanNextToken_preprocess (active n b) = .ok (some (dashPrep n b,(dashPrepPair n b).2)) at h
  rwa [dashChar] at h
lemma dashFound (n b : Bool) : (scanNextToken (active n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def dash (n b : Bool) := (scanNextToken (active n b)).toOption.join.getD (seed n b)
lemma dashStep (n b : Bool) : scanNextToken (active n b) = .ok (some (dash n b)) := result_default_eq _ (dashFound n b) (seed n b)
lemma dashFlags (n b : Bool) : (dashPrep n b).inFlow = false ∧ (active n b).currentIndent ≤ ((dashPrep n b).col : Int) := by cases n <;> cases b <;> native_decide
lemma dashRaw (n b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (dashPrep n b).allowDirectives then {dashPrep n b with allowDirectives := false,documentEverStarted := true} else dashPrep n b)
    '-' = .ok (some (dash n b)) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma dashOrigins (n b : Bool) : SequenceTraceOrigins (start n b) [] (dash n b) :=
  (activeOrigins n b).actual_dash (activeBundle n b) (dashWalk n b) (dashFlags n b).1 (dashRaw n b) (dashFlags n b).2
lemma dashBundle (n b : Bool) : ScanBundle (dash n b) := (activeBundle n b).step (dashStep n b)

lemma questionPrepFound (n b : Bool) : (scanNextToken_preprocess (dash n b)).toOption.join.isSome := by
  cases n <;> cases b <;> native_decide
def questionPair (n b : Bool) := (scanNextToken_preprocess (dash n b)).toOption.join.getD (seed n b,'?')
abbrev questionPrep (n b : Bool) := (questionPair n b).1
lemma questionChar (n b : Bool) : (questionPair n b).2 = '?' := by cases n <;> cases b <;> native_decide
lemma questionWalk (n b : Bool) : scanNextToken_preprocess (dash n b) = .ok (some (questionPrep n b,'?')) := by
  have h := result_default_eq (scanNextToken_preprocess (dash n b)) (questionPrepFound n b) (seed n b,'?')
  change scanNextToken_preprocess (dash n b) = .ok (some (questionPrep n b,(questionPair n b).2)) at h
  rwa [questionChar] at h
lemma questionFound (n b : Bool) : (scanNextToken (dash n b)).toOption.join.isSome := by
  cases n <;> cases b <;> native_decide
def mapped (n b : Bool) := (scanNextToken (dash n b)).toOption.join.getD (seed n b)
lemma questionStep (n b : Bool) : scanNextToken (dash n b) = .ok (some (mapped n b)) :=
  result_default_eq _ (questionFound n b) (seed n b)
lemma questionRaw (n b : Bool) : scanNextToken_dispatchBlockIndicators
    (if (questionPrep n b).allowDirectives then {questionPrep n b with allowDirectives := false,documentEverStarted := true} else questionPrep n b)
    '?' = .ok (some (mapped n b)) := by
  apply RebuiltNestedFixture.ok_of_toOption
  cases n <;> cases b <;> native_decide
lemma questionFlags (n b : Bool) : (questionPrep n b).inFlow = false ∧ (dash n b).currentIndent < ((questionPrep n b).col:Int) := by
  cases n <;> cases b <;> native_decide
lemma produced (n b : Bool) : ∃ (root : Fin (mapped n b).indents.size) (slot : SurfPos),
    root.val = (dash n b).indents.size-1 ∧ OriginalSequenceMapPending (start n b) [] [] (mapped n b) root slot := by
  obtain ⟨root,slot,index,current⟩ := (dashOrigins n b).original_frames_at (dashBundle n b)
  obtain ⟨returned,same,linked⟩ := current.actual_question_frames (dashBundle n b) (questionWalk n b)
    (questionFlags n b).1 (questionRaw n b) (questionFlags n b).2
  exact ⟨returned,slot,same.trans index,linked⟩
lemma currentQuestion (n b : Bool) : QuestionTraceOrigins (start n b) [] (mapped n b) := by
  obtain ⟨_,_,_,current⟩ := produced n b
  simpa only [List.append_nil] using current.question_origins
lemma marks (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (mapped n b) =
    (if n then if b then [0,2,4] else [0,2,6] else if b then [0,2] else [0,4]) := by
  cases n <;> cases b <;> native_decide
lemma newMark (n b : Bool) : (questionPrep n b).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (mapped n b) := by
  cases n <;> cases b <;> native_decide
lemma accepted (n b : Bool) : (scan (input n b)).isOk = true ∧ (L4YAML.TokenParser.parseYaml (input n b)).isOk = true := by
  cases n <;> cases b <;> native_decide
lemma connected (n b : Bool) :
    (∃ (root : Fin (mapped n b).indents.size) (slot : SurfPos), root.val = (dash n b).indents.size-1 ∧
      OriginalSequenceMapPending (start n b) [] [] (mapped n b) root slot) ∧
    QuestionTraceOrigins (start n b) [] (mapped n b) ∧
    (questionPrep n b).col ∈ L4YAML.Proofs.RegisterWitness.markedCols (mapped n b) ∧
    (dash n b).currentIndent < ((questionPrep n b).col:Int) ∧
    (scan (input n b)).isOk = true ∧ (L4YAML.TokenParser.parseYaml (input n b)).isOk = true :=
  ⟨produced n b,currentQuestion n b,newMark n b,(questionFlags n b).2,accepted n b⟩
end SequenceMapQuestionExecuted
