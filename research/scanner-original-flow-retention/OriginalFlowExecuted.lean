import ActualOriginalFlow
import RebuiltNestedFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.Serialization.SerializationWellFormed
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace OriginalFlowExecuted
open RebuiltNestedFixture (result_default_eq)
def input (nested landed : Bool) : String :=
  if nested then if landed then "?\n  ?\n    [&x a,*x]\n  : b\n: c\n" else "? ? [&x a,*x]\n  : b\n: c\n"
  else if landed then "?\n  [&x a,*x]\n: b\n" else "? [&x a,*x]\n: b\n"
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

lemma rootZero (n b : Bool) : (root n b).flowLevel = 0 := by cases n <;> cases b <;> native_decide
lemma activeZero (n b : Bool) : (active n b).flowLevel = 0 := by cases n <;> cases b <;> native_decide
lemma rootSurface (n b : Bool) : SDepth0 (start n b) (root n b) :=
  (scanSeed_depth0 (input n b)).2.2.1.step (rootStep n b) (scanSeed_depth0 (input n b)).1
    (rootZero n b) (scanSeed_depth0 (input n b)).2.2.2
lemma activeSurface (n b : Bool) : SDepth0 (start n b) (active n b) := by
  cases n with
  | false => exact rootSurface false b
  | true => exact (rootSurface true b).step (innerStep b) (rootZero true b) (activeZero true b) (rootBundle true b)
lemma openPrepFound (n b : Bool) : (scanNextToken_preprocess (active n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def openPair (n b : Bool) := (scanNextToken_preprocess (active n b)).toOption.join.getD (seed n b,'[')
abbrev openPrep (n b : Bool) := (openPair n b).1
lemma openChar (n b : Bool) : (openPair n b).2 = '[' := by cases n <;> cases b <;> native_decide
lemma openWalk (n b : Bool) : scanNextToken_preprocess (active n b) = .ok (some (openPrep n b,'[')) := by
  have h := result_default_eq (scanNextToken_preprocess (active n b)) (openPrepFound n b) (seed n b,'[')
  change scanNextToken_preprocess (active n b) = .ok (some (openPrep n b,(openPair n b).2)) at h
  rwa [openChar] at h
lemma openFound (n b : Bool) : (scanNextToken (active n b)).toOption.join.isSome := by cases n <;> cases b <;> native_decide
def opened (n b : Bool) := (scanNextToken (active n b)).toOption.join.getD (seed n b)
lemma openStep (n b : Bool) : scanNextToken (active n b) = .ok (some (opened n b)) := result_default_eq _ (openFound n b) (seed n b)
lemma openRaw (n b : Bool) : scanNextToken_dispatchFlowIndicators
    (if (openPrep n b).allowDirectives then {openPrep n b with allowDirectives := false,documentEverStarted := true} else openPrep n b)
    '[' = .ok (some (opened n b)) := by apply RebuiltNestedFixture.ok_of_toOption; cases n <;> cases b <;> native_decide
lemma openingGeometry (n b : Bool) : 1 ≤ (opened n b).flowLevel ∧ (active n b).currentIndent < ((openPrep n b).col : Int) := by
  cases n <;> cases b <;> native_decide
lemma produced (n b : Bool) : OriginalQuestionFlow (start n b) [] (opened n b) :=
  (activeOrigins n b).actual_flow_open (activeSurface n b) (activeBundle n b) (activeZero n b)
    (openWalk n b) (openRaw n b) (openStep n b) (openingGeometry n b).1 (openingGeometry n b).2
lemma acceptedFound (n b : Bool) : (scan (input n b)).toOption.isSome := by cases n <;> cases b <;> native_decide
def tokens (n b : Bool) := (scan (input n b)).toOption.getD #[]
lemma accepted (n b : Bool) : scan (input n b) = .ok (tokens n b) := by
  apply RebuiltNestedFixture.ok_of_toOption
  cases n <;> cases b <;> native_decide
lemma future (n b : Bool) : RunReceipt (tokens n b) (opened n b) := by
  have rootFuture := (RunReceipt.seed (accepted n b)).step (rootStep n b)
  have activeFuture : RunReceipt (tokens n b) (active n b) := by
    cases n with
    | false => exact rootFuture
    | true => exact rootFuture.step (innerStep b)
  exact activeFuture.step (openStep n b)
lemma originalMarks (n b : Bool) : L4YAML.Proofs.RegisterWitness.markedCols (opened n b) = (if n then [0,2] else [0]) := by
  cases n <;> cases b <;> native_decide
lemma connected (n b : Bool) :
    ∃ closed, FlowClosePath (opened n b) closed ∧ RunReceipt (tokens n b) closed ∧ Depth0 (start n b) closed ∧
      L4YAML.Proofs.RegisterWitness.markedCols closed = (if n then [0,2] else [0]) ∧
      ∃ gram events, ScannerSurfCorr closed gram ∧
        (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols closed,
          Owner (start n b) gram closed c ∧ TraceOwner (start n b) gram events closed c) ∧
        L4YAML.Proofs.Serialization.TokenEvents.goOut closed.tokens.toList [] = (events,[]) := by
  obtain ⟨closed,path,future,depth,marks,gram,events,corr,owners,coupled⟩ := (produced n b).accepted_close (future n b)
  exact ⟨closed,path,future,depth,marks.trans (originalMarks n b),gram,events,corr,by simpa using owners,by simpa using coupled⟩
lemma strictPack (n b : Bool) :
    ∃ closed, FlowClosePath (opened n b) closed ∧ RunReceipt (tokens n b) closed ∧ Depth0 (start n b) closed ∧
      ∃ gram, ScannerSurfCorr closed gram ∧
        ∃ ns : List Nat, L4YAML.Proofs.RegisterWitness.MarkedColsIn closed ns ∧
          ∀ nv ∈ ns, ∀ line ind value, SSLComments gram line → SIndent nv line ind → GLit ':' ind value →
            ∀ ending, SBlockIndented nv .blockOut value ending →
              ResumeFrames (SLYamlStream (start n b)) [L4YAML.Proofs.IndentStackCover.FrameLevel.map nv] ending :=
  (produced n b).accepted_value_pack (future n b)

end OriginalFlowExecuted
