import ActualEnclosingSequence
import NestedSequenceContinue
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
namespace NestedReturnExecuted
open RebuiltNestedFixture (result_default_eq)
def input (nested landed : Bool) : String :=
  if nested then if landed then "?\n  ?\n  - - a\n    - a\n  - a\n  : d\n: e\n" else "? ? - - a\n      - a\n    - a\n  : d\n: e\n"
  else if landed then "?\n- - a\n  - a\n- a\n: d\n" else "? - - a\n    - a\n  - a\n: d\n"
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

lemma nestedDashPrepFound (n b : Bool) : (scanNextToken_preprocess (dash n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def nestedDashPair (n b : Bool) := (scanNextToken_preprocess (dash n b)).toOption.join.getD (seed n b,'-')
abbrev nestedDashPrep (n b : Bool) := (nestedDashPair n b).1
lemma nestedDashChar (n b : Bool) : (nestedDashPair n b).2 = '-' := by cases n <;> cases b <;> native_decide
lemma nestedDashWalk (n b : Bool) : scanNextToken_preprocess (dash n b) = .ok (some (nestedDashPrep n b,'-')) := by
  have h := result_default_eq (scanNextToken_preprocess (dash n b)) (nestedDashPrepFound n b) (seed n b,'-')
  change scanNextToken_preprocess (dash n b) = .ok (some (nestedDashPrep n b,(nestedDashPair n b).2)) at h
  rwa [nestedDashChar] at h
lemma nestedDashFound (n b : Bool) : (scanNextToken (dash n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def nestedDashState (n b : Bool) := (scanNextToken (dash n b)).toOption.join.getD (seed n b)
lemma nestedDashStep (n b : Bool) : scanNextToken (dash n b) = .ok (some (nestedDashState n b)) := result_default_eq _ (nestedDashFound n b) (seed n b)
lemma nestedDashRaw (n b : Bool) : scanNextToken_dispatchBlockIndicators (if (nestedDashPrep n b).allowDirectives then {nestedDashPrep n b with allowDirectives := false,documentEverStarted := true} else nestedDashPrep n b) '-' = .ok (some (nestedDashState n b)) := by
  apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma nestedDashFlags (n b : Bool) : (nestedDashPrep n b).inFlow = false ∧
    (dash n b).currentIndent < ((nestedDashPrep n b).col:Int) := by cases n <;> cases b <;> native_decide
lemma nestedDashBundle (n b : Bool) : ScanBundle (nestedDashState n b) := (dashBundle n b).step (nestedDashStep n b)

lemma firstItemPrepFound (n b : Bool) : (scanNextToken_preprocess (nestedDashState n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def firstItemPair (n b : Bool) := (scanNextToken_preprocess (nestedDashState n b)).toOption.join.getD (seed n b,'a')
abbrev firstItemPrep (n b : Bool) := (firstItemPair n b).1
lemma firstItemChar (n b : Bool) : (firstItemPair n b).2 = 'a' := by cases n <;> cases b <;> native_decide
lemma firstItemWalk (n b : Bool) : scanNextToken_preprocess (nestedDashState n b) = .ok (some (firstItemPrep n b,'a')) := by
  have h := result_default_eq (scanNextToken_preprocess (nestedDashState n b)) (firstItemPrepFound n b) (seed n b,'a')
  change scanNextToken_preprocess (nestedDashState n b) = .ok (some (firstItemPrep n b,(firstItemPair n b).2)) at h
  rwa [firstItemChar] at h
lemma firstItemFound (n b : Bool) : (scanNextToken (nestedDashState n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def firstItemState (n b : Bool) := (scanNextToken (nestedDashState n b)).toOption.join.getD (seed n b)
lemma firstItemStep (n b : Bool) : scanNextToken (nestedDashState n b) = .ok (some (firstItemState n b)) := result_default_eq _ (firstItemFound n b) (seed n b)
lemma firstItemRaw (n b : Bool) : scanNextToken_dispatchContent (if (firstItemPrep n b).allowDirectives then {firstItemPrep n b with allowDirectives := false,documentEverStarted := true} else firstItemPrep n b) 'a' = .ok (firstItemState n b) := by
  apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma firstItemFlags (n b : Bool) : (firstItemPrep n b).inFlow = false ∧
    ((if (firstItemPrep n b).allowDirectives then {firstItemPrep n b with allowDirectives := false,documentEverStarted := true} else firstItemPrep n b).col = 0 → atDocumentBoundary (if (firstItemPrep n b).allowDirectives then {firstItemPrep n b with allowDirectives := false,documentEverStarted := true} else firstItemPrep n b) = false) ∧
    (nestedDashState n b).currentIndent < ((firstItemPrep n b).col:Int) := by cases n <;> cases b <;> native_decide
lemma firstItemBundle (n b : Bool) : ScanBundle (firstItemState n b) := (nestedDashBundle n b).step (firstItemStep n b)

lemma nextInnerPrepFound (n b : Bool) : (scanNextToken_preprocess (firstItemState n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def nextInnerPair (n b : Bool) := (scanNextToken_preprocess (firstItemState n b)).toOption.join.getD (seed n b,'-')
abbrev nextInnerPrep (n b : Bool) := (nextInnerPair n b).1
lemma nextInnerChar (n b : Bool) : (nextInnerPair n b).2 = '-' := by cases n <;> cases b <;> native_decide
lemma nextInnerWalk (n b : Bool) : scanNextToken_preprocess (firstItemState n b) = .ok (some (nextInnerPrep n b,'-')) := by
  have h := result_default_eq (scanNextToken_preprocess (firstItemState n b)) (nextInnerPrepFound n b) (seed n b,'-')
  change scanNextToken_preprocess (firstItemState n b) = .ok (some (nextInnerPrep n b,(nextInnerPair n b).2)) at h
  rwa [nextInnerChar] at h
lemma nextInnerFound (n b : Bool) : (scanNextToken (firstItemState n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def nextInnerState (n b : Bool) := (scanNextToken (firstItemState n b)).toOption.join.getD (seed n b)
lemma nextInnerStep (n b : Bool) : scanNextToken (firstItemState n b) = .ok (some (nextInnerState n b)) := result_default_eq _ (nextInnerFound n b) (seed n b)
lemma nextInnerRaw (n b : Bool) : scanNextToken_dispatchBlockIndicators (if (nextInnerPrep n b).allowDirectives then {nextInnerPrep n b with allowDirectives := false,documentEverStarted := true} else nextInnerPrep n b) '-' = .ok (some (nextInnerState n b)) := by
  apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma nextInnerPeek (n b : Bool) : (firstItemState n b).peek? = some '\n' := by cases n <;> cases b <;> native_decide
lemma nextInnerFlags (n b : Bool) : (nextInnerPrep n b).inFlow = false ∧ NextIsSep (firstItemState n b) ∧
    (firstItemState n b).needIndentCheck = false ∧ L4YAML.Proofs.FlowAdjacency.LastTokenReal (firstItemState n b).tokens ∧
    (firstItemState n b).line < (nextInnerPrep n b).line ∧ (firstItemState n b).currentIndent = ((nextInnerPrep n b).col:Int) := by
  have next : NextIsSep (firstItemState n b) := by unfold NextIsSep; rw [nextInnerPeek]; decide
  refine ⟨?_,next,?_,?_,?_,?_⟩
  all_goals try unfold L4YAML.Proofs.FlowAdjacency.LastTokenReal
  all_goals cases n <;> cases b <;> native_decide
lemma nextInnerBundle (n b : Bool) : ScanBundle (nextInnerState n b) := (firstItemBundle n b).step (nextInnerStep n b)

lemma secondItemPrepFound (n b : Bool) : (scanNextToken_preprocess (nextInnerState n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def secondItemPair (n b : Bool) := (scanNextToken_preprocess (nextInnerState n b)).toOption.join.getD (seed n b,'a')
abbrev secondItemPrep (n b : Bool) := (secondItemPair n b).1
lemma secondItemChar (n b : Bool) : (secondItemPair n b).2 = 'a' := by cases n <;> cases b <;> native_decide
lemma secondItemWalk (n b : Bool) : scanNextToken_preprocess (nextInnerState n b) = .ok (some (secondItemPrep n b,'a')) := by
  have h := result_default_eq (scanNextToken_preprocess (nextInnerState n b)) (secondItemPrepFound n b) (seed n b,'a')
  change scanNextToken_preprocess (nextInnerState n b) = .ok (some (secondItemPrep n b,(secondItemPair n b).2)) at h
  rwa [secondItemChar] at h
lemma secondItemFound (n b : Bool) : (scanNextToken (nextInnerState n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def secondItemState (n b : Bool) := (scanNextToken (nextInnerState n b)).toOption.join.getD (seed n b)
lemma secondItemStep (n b : Bool) : scanNextToken (nextInnerState n b) = .ok (some (secondItemState n b)) := result_default_eq _ (secondItemFound n b) (seed n b)
lemma secondItemRaw (n b : Bool) : scanNextToken_dispatchContent (if (secondItemPrep n b).allowDirectives then {secondItemPrep n b with allowDirectives := false,documentEverStarted := true} else secondItemPrep n b) 'a' = .ok (secondItemState n b) := by
  apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma secondItemFlags (n b : Bool) : (secondItemPrep n b).inFlow = false ∧
    ((if (secondItemPrep n b).allowDirectives then {secondItemPrep n b with allowDirectives := false,documentEverStarted := true} else secondItemPrep n b).col = 0 → atDocumentBoundary (if (secondItemPrep n b).allowDirectives then {secondItemPrep n b with allowDirectives := false,documentEverStarted := true} else secondItemPrep n b) = false) ∧
    (nextInnerState n b).currentIndent < ((secondItemPrep n b).col:Int) := by cases n <;> cases b <;> native_decide
lemma secondItemBundle (n b : Bool) : ScanBundle (secondItemState n b) := (nextInnerBundle n b).step (secondItemStep n b)

lemma outerDashPrepFound (n b : Bool) : (scanNextToken_preprocess (secondItemState n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def outerDashPair (n b : Bool) := (scanNextToken_preprocess (secondItemState n b)).toOption.join.getD (seed n b,'-')
abbrev outerDashPrep (n b : Bool) := (outerDashPair n b).1
lemma outerDashChar (n b : Bool) : (outerDashPair n b).2 = '-' := by cases n <;> cases b <;> native_decide
lemma outerDashWalk (n b : Bool) : scanNextToken_preprocess (secondItemState n b) = .ok (some (outerDashPrep n b,'-')) := by
  have h := result_default_eq (scanNextToken_preprocess (secondItemState n b)) (outerDashPrepFound n b) (seed n b,'-')
  change scanNextToken_preprocess (secondItemState n b) = .ok (some (outerDashPrep n b,(outerDashPair n b).2)) at h
  rwa [outerDashChar] at h
lemma outerDashFound (n b : Bool) : (scanNextToken (secondItemState n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def outerDashState (n b : Bool) := (scanNextToken (secondItemState n b)).toOption.join.getD (seed n b)
lemma outerDashStep (n b : Bool) : scanNextToken (secondItemState n b) = .ok (some (outerDashState n b)) := result_default_eq _ (outerDashFound n b) (seed n b)
lemma outerDashRaw (n b : Bool) : scanNextToken_dispatchBlockIndicators (if (outerDashPrep n b).allowDirectives then {outerDashPrep n b with allowDirectives := false,documentEverStarted := true} else outerDashPrep n b) '-' = .ok (some (outerDashState n b)) := by
  apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma outerDashPeek (n b : Bool) : (secondItemState n b).peek? = some '\n' := by cases n <;> cases b <;> native_decide
lemma outerDashFlags (n b : Bool) : (outerDashPrep n b).inFlow = false ∧ NextIsSep (secondItemState n b) ∧
    (secondItemState n b).needIndentCheck = false ∧ L4YAML.Proofs.FlowAdjacency.LastTokenReal (secondItemState n b).tokens ∧
    (secondItemState n b).line < (outerDashPrep n b).line ∧ (secondItemState n b).col ≠ 0 := by
  have next : NextIsSep (secondItemState n b) := by unfold NextIsSep; rw [outerDashPeek]; decide
  refine ⟨?_,next,?_,?_,?_,?_⟩
  all_goals try unfold L4YAML.Proofs.FlowAdjacency.LastTokenReal
  all_goals cases n <;> cases b <;> native_decide
lemma outerDashBundle (n b : Bool) : ScanBundle (outerDashState n b) := (secondItemBundle n b).step (outerDashStep n b)

lemma outerItemPrepFound (n b : Bool) : (scanNextToken_preprocess (outerDashState n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def outerItemPair (n b : Bool) := (scanNextToken_preprocess (outerDashState n b)).toOption.join.getD (seed n b,'a')
abbrev outerItemPrep (n b : Bool) := (outerItemPair n b).1
lemma outerItemChar (n b : Bool) : (outerItemPair n b).2 = 'a' := by cases n <;> cases b <;> native_decide
lemma outerItemWalk (n b : Bool) : scanNextToken_preprocess (outerDashState n b) = .ok (some (outerItemPrep n b,'a')) := by
  have h := result_default_eq (scanNextToken_preprocess (outerDashState n b)) (outerItemPrepFound n b) (seed n b,'a')
  change scanNextToken_preprocess (outerDashState n b) = .ok (some (outerItemPrep n b,(outerItemPair n b).2)) at h
  rwa [outerItemChar] at h
lemma outerItemFound (n b : Bool) : (scanNextToken (outerDashState n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def outerItemState (n b : Bool) := (scanNextToken (outerDashState n b)).toOption.join.getD (seed n b)
lemma outerItemStep (n b : Bool) : scanNextToken (outerDashState n b) = .ok (some (outerItemState n b)) := result_default_eq _ (outerItemFound n b) (seed n b)
lemma outerItemRaw (n b : Bool) : scanNextToken_dispatchContent (if (outerItemPrep n b).allowDirectives then {outerItemPrep n b with allowDirectives := false,documentEverStarted := true} else outerItemPrep n b) 'a' = .ok (outerItemState n b) := by
  apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma outerItemFlags (n b : Bool) : (outerItemPrep n b).inFlow = false ∧
    ((if (outerItemPrep n b).allowDirectives then {outerItemPrep n b with allowDirectives := false,documentEverStarted := true} else outerItemPrep n b).col = 0 → atDocumentBoundary (if (outerItemPrep n b).allowDirectives then {outerItemPrep n b with allowDirectives := false,documentEverStarted := true} else outerItemPrep n b) = false) ∧
    (outerDashState n b).currentIndent < ((outerItemPrep n b).col:Int) := by cases n <;> cases b <;> native_decide
lemma outerItemBundle (n b : Bool) : ScanBundle (outerItemState n b) := (outerDashBundle n b).step (outerItemStep n b)

lemma nestedStarted (n b : Bool) : ∃ (parent : Fin (nestedDashState n b).indents.size) (parentSlot : SurfPos),
    parent.val = (dash n b).indents.size-1 ∧ NestedSequenceOrigins (start n b) [] (nestedDashState n b) parent parentSlot := by
  obtain ⟨parent,parentSlot,index,_,current⟩ := (dashOrigins n b).actual_nested_dash (dashBundle n b) (nestedDashWalk n b)
    (nestedDashFlags n b).1 (nestedDashRaw n b) (nestedDashFlags n b).2
  exact ⟨parent,parentSlot,index,current⟩

lemma innerCompleted1 (n b : Bool) : ∃ (parent : Fin (firstItemState n b).indents.size) (parentSlot : SurfPos),
    parent.val = (dash n b).indents.size-1 ∧ NestedSequenceCompletedOrigins (start n b) [] (firstItemState n b) parent parentSlot := by
  obtain ⟨parent,parentSlot,index,current⟩ := nestedStarted n b
  obtain ⟨returned,same,finished⟩ := current.actual_leaf (nestedDashBundle n b) (firstItemWalk n b)
    (firstItemFlags n b).1 (firstItemFlags n b).2.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (firstItemRaw n b) (firstItemFlags n b).2.2
  exact ⟨returned,parentSlot,same.trans index,finished⟩

lemma innerContinued (n b : Bool) : ∃ (parent : Fin (nextInnerState n b).indents.size) (parentSlot : SurfPos),
    parent.val = (dash n b).indents.size-1 ∧ NestedSequenceOrigins (start n b) [] (nextInnerState n b) parent parentSlot := by
  obtain ⟨parent,parentSlot,index,current⟩ := innerCompleted1 n b
  obtain ⟨returned,same,continued⟩ := current.actual_inner_dash (firstItemBundle n b) (nextInnerWalk n b)
    (nextInnerFlags n b).1 (nextInnerRaw n b) (nextInnerFlags n b).2.1 (nextInnerFlags n b).2.2.1
    (nextInnerFlags n b).2.2.2.1 (nextInnerFlags n b).2.2.2.2.1 (nextInnerFlags n b).2.2.2.2.2
  exact ⟨returned,parentSlot,same.trans index,continued⟩

lemma innerCompleted2 (n b : Bool) : ∃ (parent : Fin (secondItemState n b).indents.size) (parentSlot : SurfPos),
    parent.val = (dash n b).indents.size-1 ∧ NestedSequenceCompletedOrigins (start n b) [] (secondItemState n b) parent parentSlot := by
  obtain ⟨parent,parentSlot,index,current⟩ := innerContinued n b
  obtain ⟨returned,same,finished⟩ := current.actual_leaf (nextInnerBundle n b) (secondItemWalk n b)
    (secondItemFlags n b).1 (secondItemFlags n b).2.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (secondItemRaw n b) (secondItemFlags n b).2.2
  exact ⟨returned,parentSlot,same.trans index,finished⟩

/-- Observe optional rows before using any proof-dependent Fin index. -/
lemma originalParentObservation (n b : Bool) :
    ((secondItemState n b).indents[(dash n b).indents.size-1]?).map IndentEntry.column = some ((outerDashPrep n b).col:Int) := by
  cases n <;> cases b <;> native_decide
lemma originalParentColumn (n b : Bool) (parent : Fin (secondItemState n b).indents.size)
    (index : parent.val = (dash n b).indents.size-1) :
    (secondItemState n b).indents[parent].column = ((outerDashPrep n b).col:Int) := by
  have found := congrArg (Option.map IndentEntry.column) (Array.getElem?_eq_getElem parent.isLt)
  have changed := congrArg (fun i : Nat => ((secondItemState n b).indents[i]?).map IndentEntry.column) index
  exact Option.some.inj (found.symm.trans (changed.trans (originalParentObservation n b)))
lemma produced (n b : Bool) : SequenceTraceOrigins (start n b) [] (outerDashState n b) := by
  obtain ⟨parent,parentSlot,index,current⟩ := innerCompleted2 n b
  exact current.actual_enclosing_dash (secondItemBundle n b) (outerDashWalk n b)
    (outerDashFlags n b).1 (outerDashRaw n b) (outerDashFlags n b).2.1 (outerDashFlags n b).2.2.1
    (outerDashFlags n b).2.2.2.1 (outerDashFlags n b).2.2.2.2.1 (outerDashFlags n b).2.2.2.2.2
    (originalParentColumn n b parent index)
lemma completed (n b : Bool) : CompletedTraceOrigins (start n b) [] (outerItemState n b) :=
  (produced n b).actual_leaf_live (outerDashBundle n b) (outerItemWalk n b)
    (outerItemFlags n b).1 (outerItemFlags n b).2.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (outerItemRaw n b) (outerItemFlags n b).2.2
lemma finalFamily (n b : Bool) : CompletedOwnerFamily (start n b) [] (outerItemState n b) :=
  (completed n b).owner_family (outerItemBundle n b)
lemma marked (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (outerItemState n b) = (if n then [0,2] else [0]) := by
  cases n <;> cases b <;> native_decide
lemma accepted (n b : Bool) : (scan (input n b)).isOk = true := by cases n <;> cases b <;> native_decide
lemma strictPending (n b : Bool) : ∃ (slot : SurfPos) (level : Fin (outerDashState n b).indents.size),
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (outerDashState n b),
      ∀ mid, SBlockIndented (width (outerDashState n b) level) .blockIn slot mid →
        ∀ ending, SCompactSeqTail (width (outerDashState n b) level) mid ending → ExplValueLine (start n b) column ending :=
  (produced n b).phase.pending_block_pack (outerDashBundle n b)
lemma strictCompleted (n b : Bool) : ∃ (_slot gram scan : SurfPos) (level : Fin (outerItemState n b).indents.size),
    ScannerSurfCorr (outerItemState n b) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (outerItemState n b),
      ∀ mid, SSLComments gram mid →
        ∀ ending, SCompactSeqTail (width (outerItemState n b) level) mid ending → ExplValueLine (start n b) column ending := by
  obtain ⟨slot,level,gram,scan,top,source,_,corr,whites,itemS,_⟩ := (completed n b).origin
  exact ⟨slot,gram,scan,level,corr,whites,source.pending_content_pack (marked_le_top_row (outerItemBundle n b).mono top) itemS⟩
lemma connected (n b : Bool) :
    (∃ (parent : Fin (firstItemState n b).indents.size) (parentSlot : SurfPos), parent.val = (dash n b).indents.size-1 ∧
      NestedSequenceCompletedOrigins (start n b) [] (firstItemState n b) parent parentSlot) ∧
    (∃ (parent : Fin (secondItemState n b).indents.size) (parentSlot : SurfPos), parent.val = (dash n b).indents.size-1 ∧
      NestedSequenceCompletedOrigins (start n b) [] (secondItemState n b) parent parentSlot) ∧
    SequenceTraceOrigins (start n b) [] (outerDashState n b) ∧ CompletedTraceOrigins (start n b) [] (outerItemState n b) ∧
    CompletedOwnerFamily (start n b) [] (outerItemState n b) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (outerItemState n b) = (if n then [0,2] else [0]) ∧ (scan (input n b)).isOk = true :=
  ⟨innerCompleted1 n b,innerCompleted2 n b,produced n b,completed n b,finalFamily n b,marked n b,accepted n b⟩
end NestedReturnExecuted
