import OriginalSequenceHistory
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
namespace EmptyFramesExecuted
open RebuiltNestedFixture (result_default_eq)
def input (nested landed : Bool) : String :=
  if nested then if landed then "?\n  ?\n  - - \n    - \n  - \n  : d\n: e\n" else "? ? - - \n      - \n    - \n  : d\n: e\n"
  else if landed then "?\n- - \n  - \n- \n: d\n" else "? - - \n    - \n  - \n: d\n"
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

def stage (n b : Bool) : Nat → ScannerState
  | 0 => dash n b
  | k+1 => (scanNextToken (stage n b k)).toOption.join.getD (seed n b)
def preparedPair (n b : Bool) (k : Nat) :=
  (scanNextToken_preprocess (stage n b k)).toOption.join.getD (seed n b,'?')
abbrev prepared (n b : Bool) (k : Nat) := (preparedPair n b k).1
lemma stepsFound (n b : Bool) : ∀ k : Fin 3,
    (scanNextToken (stage n b k.val)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
lemma preparationsFound (n b : Bool) : ∀ k : Fin 3,
    (scanNextToken_preprocess (stage n b k.val)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
lemma step (n b : Bool) (k : Nat) (bound : k < 3) :
    scanNextToken (stage n b k) = .ok (some (stage n b (k+1))) :=
  result_default_eq _ (stepsFound n b ⟨k,bound⟩) (seed n b)
lemma walk (n b : Bool) (k : Nat) (bound : k < 3) :
    scanNextToken_preprocess (stage n b k) = .ok (some (prepared n b k,(preparedPair n b k).2)) :=
  result_default_eq _ (preparationsFound n b ⟨k,bound⟩) (seed n b,'?')
lemma pushObservation (n b : Bool) :
    (preparedPair n b 0).2 = '-' ∧ (prepared n b 0).inFlow = false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prepared n b 0).allowDirectives then {prepared n b 0 with allowDirectives := false,documentEverStarted := true} else prepared n b 0)
      '-').toOption = some (some (stage n b 1)) ∧
    (stage n b 0).currentIndent < ((prepared n b 0).col:Int) := by cases n <;> cases b <;> native_decide
lemma emptyObservations (n b : Bool) : ∀ j : Fin 2, let k := 1+j.val
    (preparedPair n b k).2 = '-' ∧ (prepared n b k).inFlow = false ∧
    (scanNextToken_dispatchBlockIndicators
      (if (prepared n b k).allowDirectives then {prepared n b k with allowDirectives := false,documentEverStarted := true} else prepared n b k)
      '-').toOption = some (some (stage n b (k+1))) ∧
    (stage n b k).peek? = some ' ' ∧ (stage n b k).needIndentCheck = false ∧
    L4YAML.Proofs.FlowAdjacency.LastTokenReal (stage n b k).tokens ∧
    (stage n b k).line < (prepared n b k).line ∧ (stage n b k).col ≠ 0 ∧
    (((stage n b k).indents[(dash n b).indents.size-1+1-j.val]?).map IndentEntry.column = some ((prepared n b k).col:Int)) := by
  unfold L4YAML.Proofs.FlowAdjacency.LastTokenReal
  cases n <;> cases b <;> native_decide
lemma pushStep (n b : Bool) :
    SequencePhysicalStep ((dash n b).indents.size-1) .pending (stage n b 0) .pending (stage n b 1) := by
  have flags := pushObservation n b
  have walking := walk n b 0 (by decide)
  rw [flags.1] at walking
  exact .push walking flags.2.1 (RebuiltNestedFixture.ok_of_toOption flags.2.2.1) flags.2.2.2 (step n b 0 (by decide))
lemma emptyStep (n b : Bool) (j : Fin 2) :
    SequencePhysicalStep ((dash n b).indents.size-1) .pending (stage n b (1+j.val)) .pending (stage n b (1+j.val+1)) := by
  obtain ⟨character,block,raw,peek,nic,real,later,nonzero,observation⟩ := emptyObservations n b j
  have walking := walk n b (1+j.val) (by have := j.isLt; omega)
  rw [character] at walking
  have bound : (dash n b).indents.size-1+1-j.val < (stage n b (1+j.val)).indents.size := by
    by_cases fits : (dash n b).indents.size-1+1-j.val < (stage n b (1+j.val)).indents.size
    · exact fits
    · rw [Array.getElem?_eq_none (by omega)] at observation
      contradiction
  let landing : Fin (stage n b (1+j.val)).indents.size := ⟨(dash n b).indents.size-1+1-j.val,bound⟩
  have column : (stage n b (1+j.val)).indents[landing].column = ((prepared n b (1+j.val)).col:Int) := by
    rw [Array.getElem?_eq_getElem bound] at observation
    exact Option.some.inj observation
  have next : NextIsSep (stage n b (1+j.val)) := by unfold NextIsSep; rw [peek]; decide
  exact .emptyDash landing walking block (RebuiltNestedFixture.ok_of_toOption raw) next nic real later nonzero
    (by dsimp [landing]; have := j.isLt; omega) column (step n b (1+j.val) (by have := j.isLt; omega))
lemma history (n b : Bool) :
    SequencePhysicalHistory ((dash n b).indents.size-1) .pending (stage n b 0) .pending (stage n b 3) :=
  .cons (pushStep n b) <| .cons (emptyStep n b ⟨0,by decide⟩) <| .cons (emptyStep n b ⟨1,by decide⟩) .nil
lemma connectedRoot (n b : Bool) : ∃ (root : Fin (stage n b 3).indents.size) (slot : SurfPos),
    root.val = (dash n b).indents.size-1 ∧ OriginalSequencePending (start n b) [] [] (stage n b 3) root slot := by
  obtain ⟨root,slot,index,current⟩ := (dashOrigins n b).original_frames_at (dashBundle n b)
  obtain ⟨_,returned,same,linked⟩ := (history n b).preserve (dashBundle n b) ⟨root,index,current⟩
  exact ⟨returned,slot,same,linked⟩
lemma finalFamily (n b : Bool) : CompletedOwnerFamily (start n b) [] (stage n b 3) := by
  obtain ⟨root,slot,_,current⟩ := connectedRoot n b
  simpa only [List.append_nil] using current.empty_owner_family
lemma marked (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (stage n b 3) = (if n then [0,2] else [0]) := by
  cases n <;> cases b <;> native_decide
lemma accepted (n b : Bool) : (scan (input n b)).isOk = true ∧ (L4YAML.TokenParser.parseYaml (input n b)).isOk = true := by
  cases n <;> cases b <;> native_decide
lemma strictPending (n b : Bool) : ∃ (slot : SurfPos) (level : Fin (stage n b 3).indents.size),
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b 3),
      ∀ mid, SBlockIndented (width (stage n b 3) level) .blockIn slot mid →
        ∀ ending, SCompactSeqTail (width (stage n b 3) level) mid ending → ExplValueLine (start n b) column ending := by
  obtain ⟨root,slot,_,current⟩ := connectedRoot n b
  have bundle := (dashBundle n b).step (step n b 0 (by decide))
  have bundle := bundle.step (step n b 1 (by decide))
  exact current.pending_block_pack (bundle.step (step n b 2 (by decide)))
lemma strictCompleted (n b : Bool) : ∃ (gram scan : SurfPos) (level : Fin (stage n b 3).indents.size),
    ScannerSurfCorr (stage n b 3) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b 3),
      ∀ mid, SSLComments gram mid →
        ∀ ending, SCompactSeqTail (width (stage n b 3) level) mid ending → ExplValueLine (start n b) column ending := by
  obtain ⟨root,slot,_,current⟩ := connectedRoot n b
  exact current.empty_completed.pending_content_pack
lemma strictValue (n b : Bool) : ∃ gram scan, ScannerSurfCorr (stage n b 3) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b 3),
      ∀ line, SSLComments gram line → ExplValueLine (start n b) column line := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := (finalFamily n b).atKey
  exact ⟨gram,scan,corr,whites,fun column member => (owners column member).surface.own_value_line⟩
end EmptyFramesExecuted
