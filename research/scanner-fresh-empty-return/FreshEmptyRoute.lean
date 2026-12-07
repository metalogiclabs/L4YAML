import MapHistoryAdvance
import MapSourceValueTransport
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.SerializationWellFormed
set_option autoImplicit false
namespace FreshEmptyReturn

/-- A fresh colon follows completed map history. Both contexts advance
    from the same original map; the new entry has an empty key. The real
    dispatcher constructs the value park and retains the original row. -/
lemma produce {start first colon gram : SurfPos} {prep after : ScannerState}
    {beforeRow : Fin prep.indents.size} {afterRow : Fin after.indents.size}
    {n : Nat} {closed opened past : List Event}
    (originalS : MapSource start first prep beforeRow)
    (widthEq : width prep beforeRow = n)
    (historyS : MapPrefix prep beforeRow first colon)
    (originalT : ∀ e ev, TCompactMap n first e ev →
      TLYamlStream start e ((closed ++ opened) ++ ev))
    (historyT : TMapPrefix n first colon past)
    (state : DocBridge.TSLYamlStream start prep gram closed (opened ++ past) [])
    (corr : ScannerSurfCorr prep colon)
    (peek : prep.peek? = some ':')
    (dispatch : scanNextToken_dispatchBlockIndicators prep ':' = .ok (some after))
    (placeholders : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv prep)
    (slotsSound : L4YAML.Proofs.PendingKeySound.SlotsOk prep)
    (sameRow : after.indents[afterRow] = prep.indents[beforeRow])
    (floor : IndentFloor after (n+1)) (next : NextIsSep after) :
    width after afterRow = n ∧ MapSource start colon after afterRow ∧
    (∀ e ev, TCompactMap n colon e ev →
      TLYamlStream start e (((closed ++ opened) ++ past) ++ ev)) ∧
    ∃ value, GLit ':' colon value ∧ ScannerSurfCorr after value ∧
      DocBridge.TSLYamlStream start after gram closed (opened ++ past) [] ∧
      TPendingNode start after false gram value closed (opened ++ past) [] := by
  have source := (originalS.after_history historyS).scanValue slotsSound
    (dispatchBlock_colon_scanValue dispatch) sameRow
  have context := trace_context_after_history originalT historyT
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
  have route : ∀ value ending trace, GLit ':' colon value →
      TBlockNode (n+1) .blockOut value ending trace →
      TLYamlStream start ending (closed ++ (opened ++ past) ++ trace) := by
    intro value ending trace token node
    have body : TCompactMap n colon ending trace := by
      simpa using TCompactMap.mk _ _ _ _ _ _ (.emptyKeyNode n _ _ _ trace token node) (.nil _ _)
    simpa only [List.append_assoc] using context ending trace body
  have widthAfter : width after afterRow = n := by
    simpa only [width,sameRow] using widthEq
  exact ⟨widthAfter,source,context,TPendingNode.colon_step state corr peek dispatch slots route floor next⟩
end FreshEmptyReturn
