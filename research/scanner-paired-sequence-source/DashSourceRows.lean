import ActualDashGeometry
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

lemma scanBlockEntry_existing_row {before after : ScannerState}
    (block : before.inFlow = false) (step : scanBlockEntry before = .ok after)
    (i : Nat) (old : i < before.indents.size) : after.indents[i]? = some before.indents[i] := by
  rw [scanBlockEntry_indents block step]
  unfold pushSequenceIndent
  split
  · simp only [ScannerState.emit]
    rw [Array.getElem?_push]
    simp [Nat.ne_of_lt old,Array.getElem?_eq_getElem old]
  · exact Array.getElem?_eq_getElem old

lemma scanBlockEntry_mapping_row {before after : ScannerState}
    (block : before.inFlow = false) (step : scanBlockEntry before = .ok after)
    (level : Fin after.indents.size) (mapping : after.indents[level].isSequence = false) :
    ∃ old : Fin before.indents.size, old.val = level.val ∧ after.indents[level] = before.indents[old] := by
  have oldBound : level.val < before.indents.size := by
    by_cases kept : level.val < before.indents.size
    · exact kept
    · exfalso
      have arrays := scanBlockEntry_indents block step
      unfold pushSequenceIndent at arrays
      split at arrays
      · simp only [ScannerState.emit] at arrays
        have size : after.indents.size = before.indents.size+1 := by rw [arrays]; simp
        have index : level.val = before.indents.size := by have := level.isLt; omega
        have found : after.indents[level.val]? = some {column := (before.col : Int),isSequence := true} := by
          rw [index,arrays]; simp
        rw [Array.getElem?_eq_getElem level.isLt] at found
        have row : after.indents[level] = {column := (before.col : Int),isSequence := true} := Option.some.inj found
        rw [row] at mapping
        contradiction
      · have size : after.indents.size = before.indents.size := congrArg Array.size arrays
        have := level.isLt
        omega
  let old : Fin before.indents.size := ⟨level.val,oldBound⟩
  have found := scanBlockEntry_existing_row block step old.val old.isLt
  change after.indents[level.val]? = some before.indents[old] at found
  rw [Array.getElem?_eq_getElem level.isLt] at found
  exact ⟨old,rfl,Option.some.inj found⟩

lemma MappingSourcePairs.scanBlockEntry {start : L4YAML.Surface.SurfPos} {before after : ScannerState}
    (sources : MappingSourcePairs start before) (block : before.inFlow = false)
    (step : scanBlockEntry before = .ok after) (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before) :
    MappingSourcePairs start after := by
  intro level nonnegative mapping
  obtain ⟨old,_,row⟩ := scanBlockEntry_mapping_row block step level mapping
  obtain ⟨first,prior,source⟩ := sources old (row ▸ nonnegative) (row ▸ mapping)
  exact ⟨first,prior,source.reindex row (fun _ marked _ =>
    (L4YAML.Proofs.RegisterWitness.scanBlockEntry_markedCols block step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before) slots).mem marked)⟩

lemma ParentSlotPair.scanBlockEntry {start slot : L4YAML.Surface.SurfPos}
    {prior : List SerializationWellFormed.Event} {before after : ScannerState}
    {old : Fin before.indents.size} {level : Fin after.indents.size}
    (source : ParentSlotPair start slot prior before old) (block : before.inFlow = false)
    (step : scanBlockEntry before = .ok after) (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (same : level.val = old.val) : ParentSlotPair start slot prior after level := by
  have actual := scanBlockEntry_existing_row block step old.val old.isLt
  have found : after.indents[level.val]? = some before.indents[old] :=
    (congrArg (fun i : Nat => after.indents[i]?) same).trans actual
  rw [Array.getElem?_eq_getElem level.isLt] at found
  exact source.reindex (Option.some.inj found) (fun _ marked _ =>
    (L4YAML.Proofs.RegisterWitness.scanBlockEntry_markedCols block step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before) slots).mem marked)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
