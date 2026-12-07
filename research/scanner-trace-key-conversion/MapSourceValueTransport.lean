module
public import MapSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner L4YAML.Surface
lemma MapSource.scanValue {start first : SurfPos} {before after : ScannerState}
    {old : Fin before.indents.size} {level : Fin after.indents.size}
    (source : MapSource start first before old)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (step : scanValue before = .ok after)
    (row : after.indents[level] = before.indents[old]) : MapSource start first after level := by
  apply source.reindex row
  intro column mark _
  exact (L4YAML.Proofs.RegisterWitness.scanValue_markedCols step
    (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before) slots).mem mark
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
