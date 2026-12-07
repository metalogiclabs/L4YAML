import RuntimeLineReadBridge
import MapSourceValueTransport
import MapHistoryAdvance
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Keep the original whole-map continuation, including arbitrary future
    map entries. The implicit value has the actual BlockNode(n+1) type. -/
lemma MapSource.empty_value_ancestors {start first colon value : SurfPos} {sc : ScannerState}
    {level : Fin sc.indents.size} (source : MapSource start first sc level)
    (history : MapPrefix sc level first colon) (token : GLit ':' colon value) :
    ∀ mid, SBlockNode (width sc level+1) .blockOut value mid →
      ∀ ending, SCompactMapTail (width sc level) mid ending →
      ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column < width sc level →
        ExplValueLine start column ending := by
  intro mid node ending tail column marked below
  exact source.resume ending (history.complete (.emptyKeyNode _ _ _ _ token node) tail)
    column marked below

lemma empty_value_trace_resume {n : Nat} {start first colon value : SurfPos}
    {prior past : List Event}
    (original : ∀ ending events, TCompactMap n first ending events →
      TLYamlStream start ending (prior ++ events))
    (history : TMapPrefix n first colon past) (token : GLit ':' colon value) :
    ∀ mid events, TBlockNode (n+1) .blockOut value mid events →
      ∀ ending rest, TCompactMapTail n mid ending rest →
        TLYamlStream start ending (prior ++ past ++ events ++ rest) := by
  intro mid events node ending rest tail
  simpa only [List.append_assoc] using original ending _
    (history.complete (.emptyKeyNode _ _ _ _ _ token node) tail)

/-- Derive the actual empty-key colon route from original history. No
    desired route, after park, or after stream is a premise. -/
lemma empty_colon_step_from_history {n : Nat} {start block first colon : SurfPos}
    {before after : ScannerState} {closed openEvents prior past : List Event}
    (state : DocBridge.TSLYamlStream start before block closed openEvents [])
    (corr : ScannerSurfCorr before colon) (peek : before.peek? = some ':')
    (step : scanNextToken_dispatchBlockIndicators before ':' = .ok (some after))
    (placeholders : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv before)
    (original : ∀ ending events, TCompactMap n first ending events →
      TLYamlStream start ending (prior ++ events))
    (history : TMapPrefix n first colon past)
    (coupled : closed ++ openEvents = prior ++ past)
    (floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor after (n+1))
    (next : NextIsSep after) :
    ∃ value, GLit ':' colon value ∧ ScannerSurfCorr after value ∧
      DocBridge.TSLYamlStream start after block closed openEvents [] ∧
      TPendingNode start after false block value closed openEvents [] := by
  have slots : before.simpleKey.possible = true → ∀ i t,
      i = before.simpleKey.tokenIndex ∨ i = before.simpleKey.tokenIndex+1 →
      before.tokens.toList[i]? = some t → t.val = .placeholder := by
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
  apply TPendingNode.colon_step state corr peek step slots ?_ floor next
  intro value ending events token node
  rw [coupled]
  simpa only [List.append_nil, List.append_assoc] using
    empty_value_trace_resume original history token ending events node ending [] (.nil _ _)

lemma fresh_colon_indents {before after : ScannerState}
    (step : scanValue before = .ok after)
    (live : (scanValueClearKey before).simpleKey.possible = true)
    (fresh : before.simpleKey.pos = before.currentPos)
    (bound : (before.col : Int) ≤ before.currentIndent) : after.indents = before.indents := by
  have identity := L4YAML.Proofs.KeySnapshot.surviving_clear_identity before live
  have clearIndents := (L4YAML.Proofs.PendingKeySound.scanValueClearKey_core before).1
  have clearTop : (scanValueClearKey before).currentIndent = before.currentIndent :=
    L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq clearIndents
  have keyCol : ((scanValueClearKey before).simpleKey.pos.col : Int) ≤
      (scanValueClearKey before).currentIndent := by
    rw [identity, fresh, clearTop]
    exact bound
  have prepared : (scanValuePrepare (scanValueClearKey before)).indents = before.indents := by
    unfold scanValuePrepare
    rw [ite_eq_left live]
    split
    · rw [ite_eq_right (by omega)]
      exact clearIndents
    · exact clearIndents
  have key : (((scanValuePrepare (scanValueClearKey before)).emit YamlToken.value).advance).indents
      = before.indents := by
    rw [L4YAML.Proofs.EmitterScannability.advance_preserves_indents]
    exact prepared
  unfold scanValue at step
  simp only [bind, Except.bind] at step
  repeat' split at step
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq] at step; subst after; exact key)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
