import AlignedFlow
import Lean
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
#print axioms ClosedFlowAt.key_completion
#print axioms FlowAt.to_inv
#print axioms FlowAt.of_inv
#print axioms FlowAt.step
#print axioms FlowAt.open_of_facts
run_cmd do
  let prior ← Lean.collectAxioms `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.flow_fold_step
  let current ← Lean.collectAxioms `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.FlowAt.step
  unless current.all (fun n => prior.contains n) do
    Lean.throwError "Aligned flow fold introduced an axiom outside the existing flow fold boundary"
  unless !current.contains ``sorryAx do
    Lean.throwError "Aligned flow fold depends on sorryAx"
  Lean.logInfo m!"Flow fold axiom boundary: existing={prior.size}, exposed={current.size}, exactSameSet={prior.all (fun n => current.contains n)}"
run_cmd do
  let prior ← Lean.collectAxioms `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.flow_open_step
  let current ← Lean.collectAxioms `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.FlowAt.open_of_facts
  unless current.all (fun n => prior.contains n) do
    Lean.throwError "Aligned opening introduced an axiom outside the existing opening boundary"
  unless !current.contains ``sorryAx do
    Lean.throwError "Aligned opening depends on sorryAx"
  Lean.logInfo m!"Flow opening axiom boundary: existing={prior.size}, exposed={current.size}, exactSameSet={prior.all (fun n => current.contains n)}"
