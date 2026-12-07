import ProducedImplicitKeyFixture
import MapSourceValueTransport
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ProducedKeyColonFixture
open ImplicitHistoryFixture
open ExecutedKeyOpeningFixture (closed prep afterKeyColon)
abbrev valueSlot : SurfPos := ⟨[' ','b','\n'],4⟩
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
lemma valueCursor : TracePrefixRuntimeFixture.cursor afterKeyColon = valueSlot := by native_decide
lemma closedBundle : ScanBundle closed :=
  (((((scanSeed_depth0 input).2.2.2.step keyStep).step colonStep).step MotionActualFixture.openedStep).step ExecutedKeyOpeningFixture.middleStep).step ExecutedKeyOpeningFixture.closedStep

/-- Actual execution-derived implicit key, original whole-map T source
    after completed k:, and the actual full colon step construct the T
    value park. No supplied after T state/pending node or desired route. -/
lemma actualKeyColon : ∃ events, TImplicitKey opening flowGram events ∧
    DocBridge.TSLYamlStream start afterKeyColon start [] events [] ∧
    TPendingNode start afterKeyColon false start valueSlot [] events [] := by
  obtain ⟨events,key,coupling⟩ := ProducedImplicitKeyFixture.actualKey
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
        closed prep ':' ExecutedKeyOpeningFixture.walk closedBundle.akpi).1 hp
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
  have same : value = valueSlot := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans valueCursor
  subst value
  exact ⟨events,key,state,pending⟩
lemma actualRows : closed.indents = #[{column := -1,isSequence := false},{column := 0,isSequence := false}] ∧
    prep.indents = #[{column := -1,isSequence := false},{column := 0,isSequence := false}] ∧
    afterKeyColon.indents = #[{column := -1,isSequence := false},{column := 0,isSequence := false}] := by native_decide
def currentRow : Fin afterKeyColon.indents.size := ⟨1,by rw [actualRows.2.2]; decide⟩
lemma currentOriginalSource : MapSource start opening afterKeyColon currentRow := by
  obtain ⟨_,_,_,old,index,original⟩ := ExecutedKeyOpeningFixture.executedUnderRunOpening
  let oldRow : Fin closed.indents.size := ⟨1,by rw [actualRows.1]; decide⟩
  have same : old = oldRow := Fin.ext index
  subst old
  let preparedRow : Fin prep.indents.size := ⟨1,by rw [actualRows.2.1]; decide⟩
  have rowBefore : prep.indents[preparedRow] = closed.indents[oldRow] := by
    simp only [actualRows.2.1,actualRows.1]
    rfl
  have prepared := original.preprocess ExecutedKeyOpeningFixture.walk rowBefore
  have slots := (L4YAML.Proofs.PendingKeySound.preprocess_sound ExecutedKeyOpeningFixture.walk
    closedBundle.sound closedBundle.mono).slots
  have rowAfter : afterKeyColon.indents[currentRow] = prep.indents[preparedRow] := by
    simp only [actualRows.2.2,actualRows.2.1]
    rfl
  exact prepared.scanValue slots (dispatchBlock_colon_scanValue ExecutedKeyOpeningFixture.rawColon) rowAfter

/-- The actual key/value phase retains both source families at its CURRENT
    scanner state, including the named original S source at its actual row.
    Metadata observations are whole row arrays, never proof-indexed natives. -/
lemma pairedKeyColon : (∃ events, TImplicitKey opening flowGram events ∧
    DocBridge.TSLYamlStream start afterKeyColon start [] events [] ∧
    TPendingNode start afterKeyColon false start valueSlot [] events []) ∧
    MapSource start opening afterKeyColon currentRow ∧
    (∀ e events, TCompactMap 0 opening e events → TLYamlStream start e events) :=
  ⟨actualKeyColon,currentOriginalSource,advancedTraceContext⟩
end ProducedKeyColonFixture
