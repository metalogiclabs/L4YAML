import FreshEmptyFixture
import ColonDispatchRoute
import FlowValueHistory
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace FreshEmptyExecuted
open FreshEmptyFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
lemma openedFound : (scanNextToken afterColon).toOption.join.isSome := by native_decide
def opened := (scanNextToken afterColon).toOption.join.getD seed
lemma openedStep : scanNextToken afterColon = .ok (some opened) := result_default_eq _ openedFound seed
lemma zeroDepths : seed.flowLevel = 0 ∧ afterKey.flowLevel = 0 ∧ afterColon.flowLevel = 0 := by native_decide
lemma positive : 1 ≤ opened.flowLevel := by native_decide
lemma beforeS : SDepth0 start afterColon := by
  have initial := scanSeed_depth0 input
  have keyS := initial.2.2.1.step keyStep zeroDepths.1 zeroDepths.2.1 initial.2.2.2
  exact keyS.step colonStep zeroDepths.2.1 zeroDepths.2.2 (initial.2.2.2.step keyStep)
lemma actualMotion : FlowMotion start opening [] opened :=
  FlowMotion.open openedStep zeroDepths.2.2 positive openWalk openCorr openEvents beforeS
    (by native_decide) (((scanSeed_depth0 input).2.2.2.step keyStep).step colonStep)
lemma middleFound : (scanNextToken opened).toOption.join.isSome := by native_decide
def middle := (scanNextToken opened).toOption.join.getD seed
lemma middleStep : scanNextToken opened = .ok (some middle) := result_default_eq _ middleFound seed
lemma middlePositive : 1 ≤ middle.flowLevel := by native_decide
lemma closedFound : (scanNextToken middle).toOption.join.isSome := by native_decide
def closed := (scanNextToken middle).toOption.join.getD seed
lemma closedStep : scanNextToken middle = .ok (some closed) := result_default_eq _ closedFound seed
lemma closedZero : closed.flowLevel = 0 := by native_decide
lemma observedPath : FlowClosePath opened closed := .step middleStep middlePositive (.close closedStep closedZero)
lemma producedClosed : ClosedFlowAt opening [] closed := (actualMotion.close_path positive observedPath).2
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
lemma prepCursor : TracePrefixRuntimeFixture.cursor prep = nextColon := by native_decide
lemma prepCorr : ScannerSurfCorr prep nextColon := by
  obtain ⟨ending,corr⟩ := scanNextToken_preprocess_corr closed flowGram closedCorr prep ':' walk
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans prepCursor) ▸ corr
lemma colonFound : (scanNextToken closed).toOption.join.isSome := by native_decide
def afterFresh := (scanNextToken closed).toOption.join.getD seed
lemma freshStep : scanNextToken closed = .ok (some afterFresh) := result_default_eq _ colonFound seed
lemma colonFlags : prep.allowDirectives = false ∧ prep.inFlow = false ∧ isValueCandidate prep = true := by native_decide
lemma rawColon : scanNextToken_dispatchBlockIndicators prep ':' = .ok (some afterFresh) := by
  have actual := colon_dispatch_of_next walk colonFlags.2.1
    (by simpa [colonFlags.1] using colonFlags.2.2) freshStep
  simpa only [colonFlags.1,Bool.false_eq_true,↓reduceIte] using actual
lemma freshRole : prep.simpleKey.possible = true ∧ prep.simpleKey.pos = prep.currentPos ∧
    prep.simpleKey ≠ closed.simpleKey := by native_decide
lemma actualRows : openPrep.indents = afterColon.indents ∧
    opened.indents = #[{column := -1,isSequence := false},{column := 0,isSequence := false}] ∧
    closed.indents = #[{column := -1,isSequence := false},{column := 0,isSequence := false}] ∧
    prep.indents = #[{column := -1,isSequence := false},{column := 0,isSequence := false}] ∧
    afterFresh.indents = #[{column := -1,isSequence := false},{column := 0,isSequence := false}] := by native_decide
def closedRow : Fin closed.indents.size := ⟨1,by rw [actualRows.2.2.1]; decide⟩
def prepRow : Fin prep.indents.size := ⟨1,by rw [actualRows.2.2.2.1]; decide⟩
def freshRow : Fin afterFresh.indents.size := ⟨1,by rw [actualRows.2.2.2.2]; decide⟩
lemma prepWidth : width prep prepRow = 0 := by simp [width,actualRows.2.2.2.1,prepRow]
lemma sameCurrentRow : afterFresh.indents[freshRow] = prep.indents[prepRow] := by
  simp only [actualRows.2.2.2.2,actualRows.2.2.2.1]; rfl
lemma sourceAtOpen : ∃ level : Fin opened.indents.size,
    level.val = 1 ∧ MapSource start start opened level := by
  let prepLevel : Fin openPrep.indents.size := ⟨mapRow.val,by rw [actualRows.1]; exact mapRow.isLt⟩
  have row : openPrep.indents[prepLevel] = afterColon.indents[mapRow] := by simp only [actualRows.1]; rfl
  have source := originalSourceS.preprocess openWalk row
  have raw := flow_open_dispatch_of_next openedStep zeroDepths.2.2 positive openWalk
  have clear : openPrep.allowDirectives = false := by native_decide
  simp only [clear,Bool.false_eq_true,↓reduceIte] at raw
  obtain ⟨level,same,original⟩ := source.flow_dispatch raw
  exact ⟨level,same,original⟩
lemma originalAtPrep : MapSource start start prep prepRow := by
  obtain ⟨old,index,source⟩ := sourceAtOpen
  obtain ⟨last,kept,original⟩ := source.flow_path positive observedPath
  have same : last = closedRow := Fin.ext (kept.trans index)
  subst last
  have row : prep.indents[prepRow] = closed.indents[closedRow] := by
    simp only [actualRows.2.2.2.1,actualRows.2.2.1]; rfl
  exact original.preprocess walk row
lemma closedBundle : ScanBundle closed :=
  ((((((scanSeed_depth0 input).2.2.2.step keyStep).step colonStep).step openedStep).step middleStep).step closedStep)
lemma commentsAfterClose : SSLComments flowGram nextColon := by
  have next : NextIsSep closed := by
    have peek : closed.peek? = some '\n' := by native_decide
    unfold NextIsSep; rw [peek]; decide
  exact comments_of_preprocess_to_zero closedCorr walk next prepCorr rfl
lemma originalSeparation : SSeparate 1 .flowOut firstValue opening := by
  exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))

/-- Only the actual flow fold supplies the completed value syntax/events.
    History ends at the fresh colon, not at the previous implicit key. -/
lemma completedHistory : ∃ events, MapPrefix prep prepRow start nextColon ∧
    TMapPrefix 0 start nextColon events ∧ goOut prep.tokens.toList [] = (events,[]) := by
  have bound : 1 ≤ minContentIndentOf closed := by native_decide
  obtain ⟨events,source,trace,coupling⟩ := FreshEmptyReturn.complete_value_history
    producedClosed closedCorr bound keySyntax.2.1 colonToken originalSeparation commentsAfterClose
    (SIndent.zero _) prepWidth (show MapPrefix prep prepRow start start from .nil _)
    (show TMapPrefix 0 start start [] from .nil _)
  exact ⟨events,source,by simpa only [List.nil_append] using trace,
    by simpa only [List.nil_append] using (preprocess_goOut walk).trans coupling⟩

lemma valueCursor : TracePrefixRuntimeFixture.cursor afterFresh = nextValue := by native_decide

/-- The accepted execution produces completed history, correct fresh
    empty-key grammar, current T value park and both original map contexts.
    No completed future key, after owner or semantic route is assumed. -/
lemma pairedFreshColon : scan input = .ok fullTokens ∧
    (prep.simpleKey.possible = true ∧ prep.simpleKey.pos = prep.currentPos ∧
      prep.simpleKey ≠ closed.simpleKey) ∧ ∃ events,
    MapSource start nextColon afterFresh freshRow ∧
    (∀ e ev, TCompactMap 0 nextColon e ev → TLYamlStream start e (events ++ ev)) ∧
    TMapPrefix 0 start nextColon events ∧
    DocBridge.TSLYamlStream start afterFresh start [] events [] ∧
    TPendingNode start afterFresh false start nextValue [] events [] := by
  refine ⟨fullAccepted,freshRole,?_⟩
  obtain ⟨events,historyS,historyT,coupling⟩ := completedHistory
  have state : DocBridge.TSLYamlStream start prep start [] ([] ++ events) [] :=
    ⟨afterColonState.stream,by simpa only [List.nil_append] using coupling⟩
  have context : ∀ e ev, TCompactMap 0 start e ev → TLYamlStream start e (([] ++ []) ++ ev) := by
    simpa only [List.nil_append] using originalTraceContext
  have placeholders := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv
    closed prep ':' walk closedBundle.akpi
  have slots := (L4YAML.Proofs.PendingKeySound.preprocess_sound walk closedBundle.sound closedBundle.mono).slots
  have floor : IndentFloor afterFresh 1 := ⟨by native_decide,by native_decide⟩
  have next : NextIsSep afterFresh := by
    have peek : afterFresh.peek? = some ' ' := by native_decide
    unfold NextIsSep; rw [peek]; decide
  obtain ⟨_,source,advanced,value,token,corr,state,pending⟩ :=
    FreshEmptyReturn.produce originalAtPrep prepWidth historyS context historyT state prepCorr
      (preprocess_some_peek walk) rawColon placeholders slots sameCurrentRow floor next
  have same : value = nextValue := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans valueCursor
  subst value
  exact ⟨events,source,by simpa only [List.nil_append] using advanced,historyT,state,pending⟩
end FreshEmptyExecuted
