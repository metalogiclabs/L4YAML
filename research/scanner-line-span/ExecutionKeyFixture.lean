import FlowPathSpan
import ProducedKeyColonFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.TokenEvents
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ExecutionKeyFixture
open ImplicitHistoryFixture
open ExecutedKeyOpeningFixture (closed prep afterKeyColon)

lemma actualOpeningDispatch : scanNextToken_dispatchFlowIndicators openPrep '[' =
    .ok (some MotionActualFixture.opened) := by
  apply TracePrefixRuntimeFixture.result_eq_of_join
  native_decide

lemma savedOriginalLine : (scanValueClearKey prep).simpleKey.possible = true ∧
    (scanValueClearKey prep).simpleKey.pos.line = openPrep.line := by native_decide

/-- The source span is not written as [a] or supplied as noBreak. Every
    character is accounted for by actual scanner transitions, and the
    successful full colon guard establishes the implicit-key line role. -/
lemma actualKey : ∃ events, TImplicitKey opening flowGram events ∧
    goOut closed.tokens.toList [] = (events,[]) := by
  obtain ⟨value,delimiter⟩ := ExecutedKeyOpeningFixture.producedDelimiter
  exact MotionActualFixture.actualMotion.implicit_key_of_runtime_role actualOpeningDispatch
    MotionActualFixture.positive ExecutedKeyOpeningFixture.observedPath ExecutedKeyOpeningFixture.walk
    openCorr ExecutedKeyOpeningFixture.closedCorr ExecutedKeyOpeningFixture.prepCorr
    (dispatchBlock_colon_scanValue ExecutedKeyOpeningFixture.rawColon)
    ExecutedKeyOpeningFixture.colonFlags.2.1 savedOriginalLine.1 savedOriginalLine.2
    (GOpt.none _) delimiter

lemma actualKeyColon : ∃ events, TImplicitKey opening flowGram events ∧
    DocBridge.TSLYamlStream start afterKeyColon start [] events [] ∧
    TPendingNode start afterKeyColon false start ProducedKeyColonFixture.valueSlot [] events [] := by
  obtain ⟨events,key,coupling⟩ := actualKey
  have before : DocBridge.TSLYamlStream start closed start [] events [] :=
    ⟨afterColonState.stream,by simpa only [List.nil_append] using coupling⟩
  have prepared : DocBridge.TSLYamlStream start prep start [] events [] :=
    ⟨before.stream,(preprocess_goOut ExecutedKeyOpeningFixture.walk).trans before.events⟩
  have slots : prep.simpleKey.possible = true → ∀ i t,
      i = prep.simpleKey.tokenIndex ∨ i = prep.simpleKey.tokenIndex+1 →
      prep.tokens.toList[i]? = some t → t.val = .placeholder := by
    intro hp i t hi ht
    obtain ⟨h1,h2,h3,h4⟩ :=
      (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv
        closed prep ':' ExecutedKeyOpeningFixture.walk ProducedKeyColonFixture.closedBundle.akpi).1 hp
    rw [Array.getElem?_toList] at ht
    rcases hi with rfl | rfl
    · rw [Array.getElem?_eq_getElem h1] at ht
      cases ht
      exact h3 h1
    · rw [Array.getElem?_eq_getElem h2] at ht
      cases ht
      exact h4 h2
  have route : ∀ value ending trace, GLit ':' flowGram value → TBlockNode 1 .blockOut value ending trace →
      TLYamlStream start ending ([] ++ events ++ trace) := by
    intro value ending trace token node
    have body : TCompactMap 0 opening ending (events ++ trace) := by
      simpa using TCompactMap.mk _ _ _ _ _ _
        (.implicitKeyNode _ _ _ _ _ _ _ key token node) (.nil _ _)
    simpa only [List.nil_append] using advancedTraceContext ending (events ++ trace) body
  have floor : IndentFloor afterKeyColon 1 := ⟨by native_decide,by native_decide⟩
  have next : NextIsSep afterKeyColon := by
    have peek : afterKeyColon.peek? = some ' ' := by native_decide
    unfold NextIsSep
    rw [peek]
    decide
  obtain ⟨value,token,corr,state,pending⟩ := TPendingNode.colon_step prepared
    ExecutedKeyOpeningFixture.prepCorr (preprocess_some_peek ExecutedKeyOpeningFixture.walk)
    ExecutedKeyOpeningFixture.rawColon slots route floor next
  have same : value = ProducedKeyColonFixture.valueSlot :=
    (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans ProducedKeyColonFixture.valueCursor
  subst value
  exact ⟨events,key,state,pending⟩

lemma pairedCurrentPhase :
    (∃ events, TImplicitKey opening flowGram events ∧
      DocBridge.TSLYamlStream start afterKeyColon start [] events [] ∧
      TPendingNode start afterKeyColon false start ProducedKeyColonFixture.valueSlot [] events []) ∧
    MapSource start opening afterKeyColon ProducedKeyColonFixture.currentRow :=
  ⟨actualKeyColon,ProducedKeyColonFixture.currentOriginalSource⟩
end ExecutionKeyFixture
