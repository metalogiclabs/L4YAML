import RootTraceOwnership
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

lemma ParentTraceRetain.reindex {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size}
    (retained : ParentTraceRetain start slot prior before old)
    (row : after.indents[level] = before.indents[old])
    (cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ≤ width after level → c ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    ParentTraceRetain start slot prior after level := by
  have widths : width after level = width before old := by simp only [width,row]
  have moved := TraceRetain.restrict retained (by simpa only [widths] using cover)
  simpa only [ParentTraceRetain,TraceRetain,Fill,TraceFill,widths,row] using moved

lemma ParentTraceRetain.preprocess {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size} {ch : Char}
    (retained : ParentTraceRetain start slot prior before old)
    (walk : scanNextToken_preprocess before = .ok (some (after,ch)))
    (row : after.indents[level] = before.indents[old]) :
    ParentTraceRetain start slot prior after level :=
  retained.reindex row (fun _ marked _ =>
    (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem marked)

lemma ParentTraceRetain.scanKey {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size}
    (retained : ParentTraceRetain start slot prior before old)
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (top : before.currentIndent ≤ (before.col : Int))
    (sameIndex : level.val = old.val) (proper : width before old < before.col) :
    ParentTraceRetain start slot prior after level := by
  have actual := scanKey_existing_row block step old.val old.isLt
  have row : after.indents[level] = before.indents[old] := by
    have found : after.indents[level.val]? = some before.indents[old] :=
      (congrArg (fun i => after.indents[i]?) sameIndex).trans actual
    rw [Array.getElem?_eq_getElem level.isLt] at found
    exact Option.some.inj found
  have widths : width after level = width before old := by simp only [width,row]
  apply retained.reindex row
  intro c marked below
  exact scanKey_ancestor_survival block step slots base top c marked (by omega)

lemma ParentTraceRetain.scanBlockEntry {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size}
    (retained : ParentTraceRetain start slot prior before old) (block : before.inFlow = false)
    (step : scanBlockEntry before = .ok after) (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (same : level.val = old.val) : ParentTraceRetain start slot prior after level := by
  have actual := scanBlockEntry_existing_row block step old.val old.isLt
  have found : after.indents[level.val]? = some before.indents[old] :=
    (congrArg (fun i : Nat => after.indents[i]?) same).trans actual
  rw [Array.getElem?_eq_getElem level.isLt] at found
  exact retained.reindex (Option.some.inj found) (fun _ marked _ =>
    (L4YAML.Proofs.RegisterWitness.scanBlockEntry_markedCols block step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before) slots).mem marked)

lemma SeqTraceRetain.reindex {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size}
    (retained : SeqTraceRetain start slot prior before old)
    (row : after.indents[level] = before.indents[old])
    (cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ≤ width after level → c ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    SeqTraceRetain start slot prior after level := by
  have widths : width after level = width before old := by simp only [width,row]
  have moved := TraceRetain.restrict retained (by simpa only [widths] using cover)
  simpa only [SeqTraceRetain,TraceRetain,SeqFill,TraceSeqFill,widths,row] using moved

lemma SeqTraceRetain.preprocess {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size} {ch : Char}
    (retained : SeqTraceRetain start slot prior before old)
    (walk : scanNextToken_preprocess before = .ok (some (after,ch)))
    (row : after.indents[level] = before.indents[old]) :
    SeqTraceRetain start slot prior after level :=
  retained.reindex row (fun _ marked _ =>
    (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem marked)

lemma SeqTraceRetain.content {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size} {ch : Char}
    (retained : SeqTraceRetain start slot prior before old)
    (step : scanNextToken_dispatchContent before ch = .ok after)
    (same : level.val = old.val) : SeqTraceRetain start slot prior after level := by
  have arrays := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents step
  have known : after.indents[old.val]? = some before.indents[old] := by
    rw [arrays]; exact Array.getElem?_eq_getElem old.isLt
  have found : after.indents[level.val]? = some before.indents[old] :=
    (congrArg (fun i : Nat => after.indents[i]?) same).trans known
  rw [Array.getElem?_eq_getElem level.isLt] at found
  exact retained.reindex (Option.some.inj found) (fun _ marked _ =>
    (L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem marked)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
