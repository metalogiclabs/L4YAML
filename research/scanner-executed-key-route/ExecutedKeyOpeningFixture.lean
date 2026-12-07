import FlowPathDeterminism
import ColonDispatchRoute
import ClosedSequenceRoute
import MotionActualFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ExecutedKeyOpeningFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
open ImplicitHistoryFixture
abbrev opened := MotionActualFixture.opened
lemma middleFound : (scanNextToken opened).toOption.join.isSome := by native_decide
def middle := (scanNextToken opened).toOption.join.getD seed
lemma middleStep : scanNextToken opened = .ok (some middle) := result_default_eq _ middleFound seed
lemma middlePositive : 1 ≤ middle.flowLevel := by native_decide
lemma closedFound : (scanNextToken middle).toOption.join.isSome := by native_decide
def closed := (scanNextToken middle).toOption.join.getD seed
lemma closedStep : scanNextToken middle = .ok (some closed) := result_default_eq _ closedFound seed
lemma closedZero : closed.flowLevel = 0 := by native_decide
lemma observedPath : FlowClosePath opened closed := .step middleStep middlePositive (.close closedStep closedZero)
lemma producedClosed : ClosedFlowAt opening [] closed := by
  obtain ⟨_,future,level,path,receipt,surface,syntaxAtClose,_,source,context⟩ := MotionActualFixture.underRunActualFuture
  have same : future = closed := path.unique observedPath
  exact same ▸ syntaxAtClose
lemma closedCursor : TracePrefixRuntimeFixture.cursor closed = flowGram := by native_decide
lemma closedCorr : ScannerSurfCorr closed flowGram := by
  obtain ⟨ending,events,corr,_⟩ := producedClosed
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans closedCursor) ▸ corr
lemma prepFound : (scanNextToken_preprocess closed).toOption.join.isSome := by native_decide
def prepPair := (scanNextToken_preprocess closed).toOption.join.getD (seed,':')
def prep := prepPair.1
lemma prepChar : prepPair.2 = ':' := by native_decide
lemma walk : scanNextToken_preprocess closed = .ok (some (prep,':')) := by
  have actual := result_default_eq (scanNextToken_preprocess closed) prepFound (seed,':')
  change scanNextToken_preprocess closed = .ok (some (prep,prepPair.2)) at actual
  rwa [prepChar] at actual
lemma prepCursor : TracePrefixRuntimeFixture.cursor prep = flowGram := by native_decide
lemma prepCorr : ScannerSurfCorr prep flowGram := by
  obtain ⟨ending,corr⟩ := scanNextToken_preprocess_corr closed flowGram closedCorr prep ':' walk
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans prepCursor) ▸ corr
lemma colonFound : (scanNextToken closed).toOption.join.isSome := by native_decide
def afterKeyColon := (scanNextToken closed).toOption.join.getD seed
lemma keyColonStep : scanNextToken closed = .ok (some afterKeyColon) := result_default_eq _ colonFound seed
lemma colonFlags : prep.allowDirectives = false ∧ prep.inFlow = false ∧ isValueCandidate prep = true := by native_decide
lemma rawColon : scanNextToken_dispatchBlockIndicators prep ':' = .ok (some afterKeyColon) := by
  have actual := colon_dispatch_of_next walk colonFlags.2.1
    (by simpa [colonFlags.1] using colonFlags.2.2) keyColonStep
  simpa only [colonFlags.1,Bool.false_eq_true,↓reduceIte] using actual
lemma producedDelimiter : ∃ value, GLit ':' flowGram value := by
  obtain ⟨value,token,corr⟩ := dispatchBlockValue_full_prod prep flowGram prepCorr (preprocess_some_peek walk) rawColon
  exact ⟨value,token⟩
lemma routeFromAcceptedExecution : FlowRoute start opening 1 [] := by
  obtain ⟨value,colon⟩ := producedDelimiter
  exact producedClosed.inline_sequence_route closedCorr (.mk _ _) colon (by decide) (by native_decide)

/-- The outer route for this actual under-run is now derived from actual
    accepted future execution and the actual next colon producer. The
    earlier fixed kernel-written future sequence is not used. -/
lemma actualOpening : FlowAt start opening 1 [] opened :=
  FlowAt.open_from_route MotionActualFixture.openedStep MotionActualFixture.zeroDepths.2.2
    MotionActualFixture.positive openWalk openCorr openEvents MotionActualFixture.beforeS
    (by native_decide) (((scanSeed_depth0 input).2.2.2.step keyStep).step colonStep)
    afterColonState.stream rfl routeFromAcceptedExecution (by native_decide)
lemma executedUnderRunOpening : OpenUnderRun start afterColon openPrep '[' ∧
    FlowAt start opening 1 [] opened ∧ ClosedFlowAt opening [] closed ∧
    (∃ level : Fin closed.indents.size, level.val = 1 ∧ MapSource start opening closed level) := by
  obtain ⟨_,future,level,path,receipt,surface,syntaxAtClose,index,original,context⟩ := MotionActualFixture.underRunActualFuture
  have same : future = closed := path.unique observedPath
  subst future
  exact ⟨actualUnderRun,actualOpening,producedClosed,level,index,original⟩
end ExecutedKeyOpeningFixture
