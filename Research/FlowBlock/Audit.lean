module
import all Research.FlowBlock.ProofPacket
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
  let names := [``FlowBlockResearch.TraceKeyLift.implicitKey_of_flow,
    ``FlowBlockResearch.flow_fold_step_retained, ``FlowBlockResearch.flow_fold_step_pinned,
    ``FlowBlockResearch.flow_open_step_named, ``FlowBlockResearch.Producer.key_of_keyWalkB,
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
