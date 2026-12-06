import FlowKeyFromClose
import Lean
open Lean
run_cmd do
  for (baseline,exposed) in #[
      (`L4YAML.Proofs.Serialization.TraceOf.StreamBridge.flow_fold_step,
        `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.FlowAt.step),
      (`L4YAML.Proofs.Serialization.TraceOf.StreamBridge.flow_open_step,
        `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.FlowAt.open_of_facts)] do
    let original ← collectAxioms baseline
    let current ← collectAxioms exposed
    unless current.all (fun n => original.contains n) && original.all (fun n => current.contains n) do
      throwError "Exact inherited axiom set changed for {exposed}"
    unless !current.contains ``sorryAx do
      throwError "sorryAx reached from {exposed}"
    logInfo m!"Exact inherited axiom set PASS: {exposed}, {current.size} axioms"
  let flowTypes := #[
    `L4YAML.Proofs.Serialization.TraceOf.TFlowNode,
    `L4YAML.Proofs.Serialization.TraceOf.TFlowContent,
    `L4YAML.Proofs.Serialization.TraceOf.TCFlowJsonContent,
    `L4YAML.Proofs.Serialization.TraceOf.TCFlowJsonNode,
    `L4YAML.Proofs.Serialization.TraceOf.TFlowSequence,
    `L4YAML.Proofs.Serialization.TraceOf.TFlowSeqEntries,
    `L4YAML.Proofs.Serialization.TraceOf.TFlowSeqEntry,
    `L4YAML.Proofs.Serialization.TraceOf.TFlowMapping,
    `L4YAML.Proofs.Serialization.TraceOf.TFlowMapEntries,
    `L4YAML.Proofs.Serialization.TraceOf.TFlowMapEntry]
  let env ← getEnv
  let mut total := 0
  for typ in flowTypes do
    match env.find? typ with
    | some (.inductInfo info) =>
      total := total + info.ctors.length
      logInfo m!"Projection constructor inventory: {typ}, {info.ctors.length}"
    | _ => throwError "Expected an inductive source grammar: {typ}"
    let projection := typ ++ `to_surface
    let axioms ← collectAxioms projection
    unless axioms.all (fun n => n == ``propext) do
      throwError "Projection exceeded propext-only boundary: {projection}"
  let properties ← collectAxioms `L4YAML.Proofs.Serialization.TraceOf.TCNsProperties.to_surface
  unless properties.all (fun n => n == ``propext) do
    throwError "Properties projection exceeded propext-only boundary"
  for producer in #[
      `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.ClosedFlowAt.key_source,
      `L4YAML.Proofs.Serialization.TraceOf.OwnerSource.MapSource.owner_from_flow] do
    let axioms ← collectAxioms producer
    unless axioms.all (fun n => #[``propext,``Classical.choice,``Quot.sound].contains n) do
      throwError "Key producer exceeded standard-three boundary: {producer}"
  logInfo m!"Projection inventory: {flowTypes.size} flow kinds, {total} constructors; native/custom-free key producers PASS"
