import ParentSourcePairs
import SequenceOriginalSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Sequence completion is a role, not the scanner row's kind. An
    indentless sequence can use the actual mapping row at the same column. -/
def TraceSeqFill (sc : ScannerState) (level : Fin sc.indents.size)
    (slot ending : SurfPos) (events : List Event) : Prop :=
  ∃ value first rest, TBlockIndented (width sc level) .blockIn slot value first ∧
    TCompactSeqTail (width sc level) value ending rest ∧ events = first ++ rest

structure SeqSlotPair (start slot : SurfPos) (prior : List Event)
    (sc : ScannerState) (level : Fin sc.indents.size) : Prop where
  surface : SeqSlot start slot sc level
  trace : ∀ ending events, TraceSeqFill sc level slot ending events →
    TLYamlStream start ending (prior ++ events)

lemma SeqSlotPair.reindex {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size}
    (source : SeqSlotPair start slot prior before old)
    (row : after.indents[level] = before.indents[old])
    (marks : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      column ≤ width after level → column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    SeqSlotPair start slot prior after level := by
  refine ⟨source.surface.reindex row marks,?_⟩
  intro ending events fill
  exact source.trace ending events (by simpa only [TraceSeqFill,width,row] using fill)

lemma SeqSlotPair.preprocess {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size} {ch : Char}
    (source : SeqSlotPair start slot prior before old)
    (walk : scanNextToken_preprocess before = .ok (some (after,ch)))
    (row : after.indents[level] = before.indents[old]) : SeqSlotPair start slot prior after level :=
  source.reindex row (fun _ member _ =>
    (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem member)

lemma SeqSlotPair.content {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {level : Fin after.indents.size} {ch : Char}
    (source : SeqSlotPair start slot prior before old)
    (step : scanNextToken_dispatchContent before ch = .ok after)
    (same : level.val = old.val) : SeqSlotPair start slot prior after level := by
  have arrays := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents step
  have known : after.indents[old.val]? = some before.indents[old] := by
    rw [arrays]; exact Array.getElem?_eq_getElem old.isLt
  have found : after.indents[level.val]? = some before.indents[old] :=
    (congrArg (fun i : Nat => after.indents[i]?) same).trans known
  rw [Array.getElem?_eq_getElem level.isLt] at found
  have row := Option.some.inj found
  exact source.reindex row (fun _ member _ =>
    (L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem member)

lemma SeqSlotPair.pending_block_pack {start slot : SurfPos} {prior : List Event} {sc : ScannerState}
    {level : Fin sc.indents.size} (source : SeqSlotPair start slot prior sc level)
    (bound : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc level) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      ∀ mid, SBlockIndented (width sc level) .blockIn slot mid →
        ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start column ending :=
  source.surface.pending_block_pack bound

lemma SeqSlotPair.pending_content_pack {start slot gram : SurfPos} {prior : List Event} {sc : ScannerState}
    {level : Fin sc.indents.size} (source : SeqSlotPair start slot prior sc level)
    (bound : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc level)
    (item : ∀ mid, SSLComments gram mid → SBlockIndented (width sc level) .blockIn slot mid) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      ∀ mid, SSLComments gram mid →
        ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start column ending :=
  source.surface.pending_content_pack bound item

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
