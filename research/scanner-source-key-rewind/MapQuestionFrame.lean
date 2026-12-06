module
public import TracePrefix
public import RunReceipt
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed

/- One proposed semantic B case, after an actual block question.  The
   mapping width is the current scanner indent projection, not another
   register or mirrored stack.  This is not the universal B/BF definition:
   the original ancestor family and the other scanner phases remain open. -/
def MapQuestionFrame (start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ first question slot block closed openEvents prior past,
    question.col = sc.currentIndent.toNat ∧
    0 ≤ sc.currentIndent ∧
    sc.explicitKeyCol = sc.currentIndent ∧
    sc.explicitKeyLine.isSome = true ∧
    sc.indents.back?.map IndentEntry.isSequence = some false ∧
    sc.pendingKeys[sc.indents.size-1]? = some sc.explicitKeyLine ∧
    GLit '?' question slot ∧ ScannerSurfCorr sc slot ∧
    TMapPrefix sc.currentIndent.toNat first question past ∧
    (∀ e events, TCompactMap sc.currentIndent.toNat first e events →
      TLYamlStream start e (prior ++ events)) ∧
    closed ++ openEvents = prior ++ past ∧
    DocBridge.TSLYamlStream start sc block closed openEvents [] ∧
    StreamBridge.TPendingNode start sc false block slot closed openEvents []

/-- The real question transition supplies the scalar/register alignment;
    its original map context/history remain accessible in the output frame.
    No finished trace, detector result or frame-output premise is assumed. -/
lemma mapQuestionFrame_of_step {start block first question : SurfPos}
    {before after : ScannerState} {closed openEvents prior past : List Event}
    (state : DocBridge.TSLYamlStream start before block closed openEvents [])
    (corr : ScannerSurfCorr before question)
    (peek : before.peek? = some '?') (noFlow : before.inFlow = false)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (top : before.currentIndent ≤ (before.col : Int))
    (step : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (original : ∀ e events, TCompactMap question.col first e events →
      TLYamlStream start e (prior ++ events))
    (history : TMapPrefix question.col first question past)
    (coupled : closed ++ openEvents = prior ++ past)
    (floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor after (question.col+1))
    (next : L4YAML.Proofs.StreamAccum.NextIsSep after) :
    MapQuestionFrame start after := by
  have scanned := L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey step
  have lo := L4YAML.Proofs.PreprocessIndentStable.scanKey_col_le_currentIndent noFlow scanned
  have hi := L4YAML.Proofs.IndentStackCover.scanKey_top_le noFlow scanned top
  have current : after.currentIndent = (before.col : Int) := Int.le_antisymm hi lo
  have width : after.currentIndent.toNat = question.col := by
    rw [current,Int.toNat_natCast]
    exact corr.col_eq.symm
  have mapping : after.indents.back?.map IndentEntry.isSequence = some false := by
    rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents noFlow scanned]
    unfold pushMappingIndent
    split
    · simp [ScannerState.emit]
    · rename_i noPush
      cases atTop : before.indents.back? with
      | none =>
        have empty : before.currentIndent = -1 := by
          simp [ScannerState.currentIndent,atTop]
        omega
      | some entry =>
        have currentTop : before.currentIndent = entry.column := by
          simp [ScannerState.currentIndent,atTop]
        have atColumn : (before.col : Int) = entry.column := by omega
        have kind := L4YAML.Proofs.PreprocessIndentStable.scanKey_top_not_sequence
          scanned noFlow atTop atColumn
        simp [kind]
  obtain ⟨line,column⟩ := L4YAML.Proofs.ExplicitKeyCoupling.scanKey_ok_explicitKey scanned
  have marked : after.pendingKeys[after.indents.size-1]? = some after.explicitKeyLine := by
    have lockstep := L4YAML.Proofs.PendingKeySound.pushMappingIndent_slots before (before.col : Int) slots
    have positive := (L4YAML.Proofs.IndentStackBase.pushMappingIndent_base before (before.col : Int) base).size_pos
    rw [L4YAML.Proofs.PendingKeySound.scanKey_pendingKeys noFlow scanned,
      L4YAML.Proofs.PreprocessIndentStable.scanKey_indents noFlow scanned,line]
    rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
    have inBounds : (pushMappingIndent before (before.col : Int)).indents.size - 1 <
        (pushMappingIndent before (before.col : Int)).pendingKeys.size := by
      have := lockstep.1
      omega
    simp [inBounds]
  obtain ⟨slot,lit,atSlot,stateAfter,pending⟩ :=
    question_step_from_history state corr peek step original history coupled floor next
  refine ⟨first,question,slot,block,closed,openEvents,prior,past,width.symm,?_,?_,?_,
    mapping,marked,lit,atSlot,?_,?_,coupled,stateAfter,pending⟩
  · rw [current]; omega
  · exact column.trans current.symm
  · simp [line]
  · simpa only [width] using history
  · simpa only [width] using original

end L4YAML.Proofs.Serialization.TraceOf
end
