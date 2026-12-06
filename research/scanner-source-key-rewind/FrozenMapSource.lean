module
public import MapSource
public import FrozenMapHistory
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Surface L4YAML.Scanner
open OwnerSource

/-- The original map context and its proper-ancestor certificate family,
    indexed only by a real current row. This is one frozen component, not
    full BF: active key/value syntax and event coupling are separate. -/
def FrozenMapSource (start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ (first : SurfPos) (level : Fin sc.indents.size), MapSource start first sc level

lemma FrozenMapSource.transport {start : SurfPos} {before after : ScannerState}
    (source : FrozenMapSource start before)
    (indents : after.indents = before.indents) (marks : after.pendingKeys = before.pendingKeys) :
    FrozenMapSource start after := by
  obtain ⟨first,oldLevel,original⟩ := source
  have sizes : after.indents.size = before.indents.size := congrArg Array.size indents
  let level : Fin after.indents.size := ⟨oldLevel.val,by rw [sizes]; exact oldLevel.isLt⟩
  have row : after.indents[level] = before.indents[oldLevel] := by simp only [indents]; rfl
  refine ⟨first,level,original.reindex row ?_⟩
  intro column member _
  simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,indents,marks] using member

lemma FrozenMapSource.flow_step {start : SurfPos} {before after : ScannerState}
    (source : FrozenMapSource start before) (flow : before.inFlow = true)
    (step : scanNextToken before = .ok (some after)) : FrozenMapSource start after :=
  source.transport (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after flow step)
    (flow_step_pendingKeys before after flow step)

end L4YAML.Proofs.Serialization.TraceOf
end
