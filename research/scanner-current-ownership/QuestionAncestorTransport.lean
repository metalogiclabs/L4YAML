module
public import IndentlessSequenceSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner

/-- A question changes the top mark, and can push a row, but does not
    replace any pre-existing indent row. -/
lemma scanKey_existing_row {before after : ScannerState}
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (i : Nat) (old : i < before.indents.size) :
    after.indents[i]? = some before.indents[i] := by
  rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents block step]
  unfold pushMappingIndent
  split
  · simp only [ScannerState.emit]
    rw [Array.getElem?_push]
    simp [Nat.ne_of_lt old,Array.getElem?_eq_getElem old]
  · exact Array.getElem?_eq_getElem old

/-- Read the surviving proper-ancestor domain from the actual question
    transition. Its new own mark cannot be mistaken for an older owner. -/
lemma scanKey_ancestor_survival {before after : ScannerState}
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (top : before.currentIndent ≤ (before.col : Int)) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after, column < before.col →
      column ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
  have cover := L4YAML.Proofs.RegisterWitness.scanKey_markedCols block step slots base top
    (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)
  intro column marked below
  have member := cover.mem marked
  simp only [Int.toNat_natCast,List.mem_cons] at member
  exact member.resolve_left (by omega)

lemma ParentSlot.scanKey {start slot : L4YAML.Surface.SurfPos} {before after : ScannerState}
    {oldLevel : Fin before.indents.size} {newLevel : Fin after.indents.size}
    (source : ParentSlot start slot before oldLevel)
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (top : before.currentIndent ≤ (before.col : Int))
    (sameIndex : newLevel.val = oldLevel.val) (proper : width before oldLevel < before.col) :
    ParentSlot start slot after newLevel := by
  have row : after.indents[newLevel] = before.indents[oldLevel] := by
    have actual := scanKey_existing_row block step oldLevel.val oldLevel.isLt
    have current : after.indents[newLevel.val]? = some before.indents[oldLevel] :=
      (congrArg (fun i => after.indents[i]?) sameIndex).trans actual
    rw [Array.getElem?_eq_getElem newLevel.isLt] at current
    exact Option.some.inj current
  apply source.reindex row
  intro column marked bound
  have equalWidth : width after newLevel = width before oldLevel := by simp only [width,row]
  exact scanKey_ancestor_survival block step slots base top column marked (by omega)

lemma SeqSlot.scanKey {start slot : L4YAML.Surface.SurfPos} {before after : ScannerState}
    {oldLevel : Fin before.indents.size} {newLevel : Fin after.indents.size}
    (source : SeqSlot start slot before oldLevel)
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (top : before.currentIndent ≤ (before.col : Int))
    (sameIndex : newLevel.val = oldLevel.val) (proper : width before oldLevel < before.col) :
    SeqSlot start slot after newLevel := by
  have row : after.indents[newLevel] = before.indents[oldLevel] := by
    have actual := scanKey_existing_row block step oldLevel.val oldLevel.isLt
    have current : after.indents[newLevel.val]? = some before.indents[oldLevel] :=
      (congrArg (fun i => after.indents[i]?) sameIndex).trans actual
    rw [Array.getElem?_eq_getElem newLevel.isLt] at current
    exact Option.some.inj current
  apply source.reindex row
  intro column marked bound
  have equalWidth : width after newLevel = width before oldLevel := by simp only [width,row]
  exact scanKey_ancestor_survival block step slots base top column marked (by omega)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
