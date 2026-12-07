import UnderRunKeyConsumer
import ProducedKeyColonFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.PreprocessIndentStable
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace UnderRunExecuted
open ImplicitHistoryFixture
open ExecutedKeyOpeningFixture (closed prep afterKeyColon)

lemma beforeDepth : Depth0 start afterColon := by
  have pending : TPendingNode start afterColon false start firstValue [] [] [] :=
    .pendingMapValue _ _ 0 [] []
      (fun e events node => by simpa using valueRoute firstValue e events colonToken node)
      colonFloor nextAfterColon
  exact ⟨⟨false,start,firstValue,[],[],[],afterColonState,pending,valueCorr,by intro h; cases h⟩,
    MotionActualFixture.beforeS,(((scanSeed_depth0 input).2.2.2.step keyStep).step colonStep)⟩

/-- Actual under-run key syntax now uses the reachable-state origin
    producer, original saved frame and successful colon validation.
    No literal no-break proof or opening-line equality is supplied. -/
lemma actualKey : ∃ events, TImplicitKey opening flowGram events ∧
    goOut closed.tokens.toList [] = (events,[]) := by
  have seedSync : L4YAML.Proofs.FlowSync.FlowSync seed := by
    unfold seed scanSeed
    split
    · exact L4YAML.Proofs.FlowSync.FlowSync.consumeBOM _
        (L4YAML.Proofs.FlowSync.FlowSync.emit _ _ (L4YAML.Proofs.FlowSync.FlowSync_mk' input))
    · exact L4YAML.Proofs.FlowSync.FlowSync.emit _ _ (L4YAML.Proofs.FlowSync.FlowSync_mk' input)
  have beforeSync := L4YAML.Proofs.FlowSync.FlowSync_scanNextToken afterKey afterColon
    (L4YAML.Proofs.FlowSync.FlowSync_scanNextToken seed afterKey seedSync keyStep) colonStep
  have prepSync := L4YAML.Proofs.FlowSync.FlowSync_preprocess afterColon openPrep '[' openWalk beforeSync
  have dispatchSync : L4YAML.Proofs.FlowSync.FlowSync (OpeningKeyOrigin.dispatchState openPrep) := by
    unfold OpeningKeyOrigin.dispatchState
    split <;> exact prepSync
  have openedSync := L4YAML.Proofs.FlowSync.FlowSync_scanNextToken afterColon MotionActualFixture.opened
    beforeSync MotionActualFixture.openedStep
  obtain ⟨value,token⟩ := ExecutedKeyOpeningFixture.producedDelimiter
  simpa only [List.nil_append] using OpeningKeyOrigin.original_key_of_actual_under_run
    beforeDepth MotionActualFixture.openedStep MotionActualFixture.zeroDepths.2.2
    MotionActualFixture.positive openWalk actualUnderRun MotionActualFixture.actualMotion
    ExecutedKeyOpeningFixture.observedPath ExecutedKeyOpeningFixture.walk openCorr
    ExecutedKeyOpeningFixture.closedCorr ExecutedKeyOpeningFixture.prepCorr
    (dispatchBlock_colon_scanValue ExecutedKeyOpeningFixture.rawColon)
    (by native_decide) (by native_decide) dispatchSync openedSync
    (by native_decide) (GOpt.none _) token

/-- The new origin-produced key feeds the actual T colon consumer while
    the original S/T map contexts remain available at its current row. -/
lemma pairedCurrent : ∃ events, TImplicitKey opening flowGram events ∧
    DocBridge.TSLYamlStream start afterKeyColon start [] events [] ∧
    TPendingNode start afterKeyColon false start ProducedKeyColonFixture.valueSlot [] events [] ∧
    MapSource start opening afterKeyColon ProducedKeyColonFixture.currentRow ∧
    (∀ e ev, TCompactMap 0 opening e ev → TLYamlStream start e ev) := by
  obtain ⟨events,key,coupling⟩ := actualKey
  have before : DocBridge.TSLYamlStream start prep start [] events [] :=
    ⟨afterColonState.stream,by simpa only [List.nil_append] using
      (preprocess_goOut ExecutedKeyOpeningFixture.walk).trans coupling⟩
  have placeholders := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv
    closed prep ':' ExecutedKeyOpeningFixture.walk ProducedKeyColonFixture.closedBundle.akpi
  have slots : prep.simpleKey.possible = true → ∀ i t,
      i = prep.simpleKey.tokenIndex ∨ i = prep.simpleKey.tokenIndex+1 →
      prep.tokens.toList[i]? = some t → t.val = .placeholder := by
    intro hp i t hi ht
    obtain ⟨h1,h2,h3,h4⟩ := placeholders.1 hp
    rw [Array.getElem?_toList] at ht
    rcases hi with rfl | rfl
    · rw [Array.getElem?_eq_getElem h1] at ht
      cases ht
      exact h3 h1
    · rw [Array.getElem?_eq_getElem h2] at ht
      cases ht
      exact h4 h2
  have route : ∀ value ending trace, GLit ':' flowGram value →
      TBlockNode 1 .blockOut value ending trace → TLYamlStream start ending ([] ++ events ++ trace) := by
    intro value ending trace token node
    have body : TCompactMap 0 opening ending (events ++ trace) := by
      simpa using TCompactMap.mk _ _ _ _ _ _ (.implicitKeyNode _ _ _ _ _ _ _ key token node) (.nil _ _)
    simpa only [List.nil_append] using advancedTraceContext ending (events ++ trace) body
  have floor : IndentFloor afterKeyColon 1 := ⟨by native_decide,by native_decide⟩
  have next : NextIsSep afterKeyColon := by
    have peek : afterKeyColon.peek? = some ' ' := by native_decide
    unfold NextIsSep; rw [peek]; decide
  obtain ⟨value,token,corr,state,pending⟩ := TPendingNode.colon_step before
    ExecutedKeyOpeningFixture.prepCorr (preprocess_some_peek ExecutedKeyOpeningFixture.walk)
    ExecutedKeyOpeningFixture.rawColon slots route floor next
  have same : value = ProducedKeyColonFixture.valueSlot :=
    (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans ProducedKeyColonFixture.valueCursor
  subst value
  exact ⟨events,key,state,pending,ProducedKeyColonFixture.currentOriginalSource,advancedTraceContext⟩
end UnderRunExecuted
