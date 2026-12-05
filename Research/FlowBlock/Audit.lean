module
import all Research.FlowBlock.SavedFlowKey
import all Research.FlowBlock.LocalKeySpan
import all Research.FlowBlock.FlowToColon
import all Research.FlowBlock.UnifiedWitness
import all Research.FlowBlock.RootProducer
import all Research.FlowBlock.ProofPacket
import all Research.FlowBlock.MappingContinuation
import all Research.FlowBlock.EndToEndWitness
import all Research.FlowBlock.Producer
import all Research.FlowBlock.OpenOrigin
import all Research.FlowBlock.FrozenFlow
import all Research.FlowBlock.RetainedClose
import all Research.FlowBlock.TraceKeyLift
import all L4YAML.Proofs.Production.StreamAccum
import all L4YAML.Proofs.Production.ScalarProduction
import all L4YAML.Proofs.Scanner.ScannerProofs
import all L4YAML.Proofs.Production.StructureProduction
import all L4YAML.Proofs.Scanner.ScannerPlainScalar
import all L4YAML.Proofs.Scanner.BlockScalarIndentFloor
import all L4YAML.Proofs.Scanner.ScannerPlainContent
import all Research.FlowBlock.ProducerTests
public meta import L4YAML.CapstoneAttr
open Lean Elab Command in
run_cmd do
  let names := [``FlowBlockResearch.RootProducer.colon_of_rootWalk,
    ``FlowBlockResearch.RootProducer.rows_produce,
    ``FlowBlockResearch.RootProducer.exclusions,
    ``FlowBlockResearch.SavedFlowKey.actualStep,
    ``FlowBlockResearch.SavedFlowKey.noSync_counterexample,
    ``FlowBlockResearch.LocalKeySpan.key_of_localWalk,
    ``FlowBlockResearch.LocalKeySpan.rows_produce,
    ``FlowBlockResearch.LocalKeySpan.multiline_walk_present,
    ``FlowBlockResearch.LocalKeySpan.exclusions,
    ``FlowBlockResearch.FlowToColon.closeThenColon,
    ``FlowBlockResearch.UnifiedWitness.traceThroughFold,
    ``FlowBlockResearch.TraceKeyLift.implicitKey_of_flow,
    ``FlowBlockResearch.flow_fold_step_retained, ``FlowBlockResearch.flow_fold_step_pinned,
    ``FlowBlockResearch.flow_open_step_named, ``FlowBlockResearch.Producer.key_of_keyWalkB,
    ``FlowBlockResearch.MappingOrigin.thaw, ``FlowBlockResearch.mapping_flow_step,
    ``FlowBlockResearch.EndToEndWitness.traceThroughFold, ``FlowBlockResearch.ProducerTests.rows_produce, ``FlowBlockResearch.ProducerTests.eventful_producer]
  let mut checked : NameSet := {}
  for n in names do
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      if [``propext,``Classical.choice,``Quot.sound].contains a then continue
      if checked.contains a then continue
      unless (← liftCoreM (L4YAML.replayBooleanAxiom a)) do
        throwError "Unvalidated axiom in {n}: {a}"
      checked := checked.insert a
  logInfo m!"Generalized handoff axiom replay passed: {checked.toList.length} nonstandard claims independently checked"

/- The final proof must spend the generated key, not silently use the earlier
hand-built grammar witness. Check its transitive proof dependency graph. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut pending := [``FlowBlockResearch.UnifiedWitness.traceThroughFold]
  let mut seen : NameSet := {}
  let mut parents : NameMap Name := {}
  repeat
    match pending with
    | [] => break
    | n :: rest =>
      pending := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        let next := ci.getUsedConstantsAsSet.toList
        for child in next do
          if !seen.contains child && !parents.contains child then
            parents := parents.insert child n
        pending := next ++ pending
  for n in [``FlowBlockResearch.RootProducer.origin_of_preprocess,
      ``FlowBlockResearch.RootProducer.mapping_at,
      ``FlowBlockResearch.RootProducer.colon_of_rootWalk,
      ``FlowBlockResearch.FlowToColon.preserve,
      ``FlowBlockResearch.SavedFlowKey.actualStep,
      ``FlowBlockResearch.LocalKeySpan.spanB_noBreak,
      ``FlowBlockResearch.LocalKeySpan.remaining_corr,
      ``FlowBlockResearch.EndToEndWitness.producedKey,
      ``FlowBlockResearch.Producer.key_of_keyWalkB_named,
      ``FlowBlockResearch.flow_open_step_named,
      ``FlowBlockResearch.flow_fold_step_pinned,
      ``FlowBlockResearch.MappingOrigin.thaw,
      ``OwnerWitness.P159.W.close_of_walkB,
      ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode.colon_step,
      ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scan_trace_of_gap] do
    unless seen.contains n do throwError "Final proof lost required producer dependency: {n}"
  for n in [``FlowBlockResearch.Concrete.key, ``FlowBlockResearch.Concrete.grammar,
      ``FlowBlockResearch.Concrete.depthAfterColon] do
    if seen.contains n then
      let mut path := [n]
      let mut cur := n
      for _ in [:100] do
        match parents.find? cur with
        | none => break
        | some par => path := par :: path; cur := par
      throwError "Final proof fell back to hand-built key path: {path}"
  logInfo "End-to-end lineage passed: root producer constructs mapping origin -> saved-key preservation and local UTF-8 span -> generated flow key -> full actual colon -> value -> EOF fold; no hand-built key fallback"
