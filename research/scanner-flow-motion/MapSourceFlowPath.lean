module
public import AcceptedFlowClose
public import MapSource
public import FrozenMapHistory
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge

lemma MapSource.transport_arrays {start first : SurfPos} {before after : ScannerState}
    {old : Fin before.indents.size} (source : MapSource start first before old)
    (indents : after.indents = before.indents) (marks : after.pendingKeys = before.pendingKeys) :
    ∃ level : Fin after.indents.size, level.val = old.val ∧ MapSource start first after level := by
  let level : Fin after.indents.size := ⟨old.val,by rw [indents]; exact old.isLt⟩
  have row : after.indents[level] = before.indents[old] := by simp only [indents]; rfl
  refine ⟨level,rfl,source.reindex row ?_⟩
  intro column member _
  simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,indents,marks] using member

lemma MapSource.flow_dispatch {start first : SurfPos} {before after : ScannerState}
    {level : Fin before.indents.size} {c : Char} (source : MapSource start first before level)
    (step : scanNextToken_dispatchFlowIndicators before c = .ok (some after)) :
    ∃ nextLevel : Fin after.indents.size, nextLevel.val = level.val ∧ MapSource start first after nextLevel :=
  source.transport_arrays
    (L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents step)
    (L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys step)

lemma MapSource.flow_step {start first : SurfPos} {before after : ScannerState}
    {level : Fin before.indents.size} (source : MapSource start first before level)
    (flow : before.inFlow = true) (step : scanNextToken before = .ok (some after)) :
    ∃ nextLevel : Fin after.indents.size, nextLevel.val = level.val ∧ MapSource start first after nextLevel :=
  source.transport_arrays
    (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after flow step)
    (flow_step_pendingKeys before after flow step)

/-- The same named original map source and its actual row survive the
    entire real path through the first outer close. History identity is
    retained; no existential replacement source or after owner is supplied. -/
lemma MapSource.flow_path {start first : SurfPos} {before after : ScannerState}
    {level : Fin before.indents.size} (source : MapSource start first before level)
    (positive : 1 ≤ before.flowLevel) (path : FlowClosePath before after) :
    ∃ nextLevel : Fin after.indents.size, nextLevel.val = level.val ∧ MapSource start first after nextLevel := by
  induction path with
  | @close before after step zero =>
    exact source.flow_step (inFlow_of_flowLevel_eq (show before.flowLevel = (before.flowLevel-1)+1 by omega)) step
  | @step before next after step nextPositive rest ih =>
    obtain ⟨mid,same,atMid⟩ := source.flow_step
      (inFlow_of_flowLevel_eq (show before.flowLevel = (before.flowLevel-1)+1 by omega)) step
    obtain ⟨last,kept,atLast⟩ := ih atMid nextPositive
    exact ⟨last,kept.trans same,atLast⟩
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
