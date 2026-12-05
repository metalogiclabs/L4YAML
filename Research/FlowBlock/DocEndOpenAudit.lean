module
import all Research.FlowBlock.DocEndOpen
import all Research.FlowBlock.BlockCarrier
import all Research.FlowBlock.ProofPacket
import all L4YAML.Proofs.Production.StreamAccum
import all L4YAML.Proofs.Production.ScalarProduction
import all L4YAML.Proofs.Scanner.ScannerProofs
import all L4YAML.Proofs.Production.StructureProduction
import all L4YAML.Proofs.Scanner.ScannerPlainScalar
import all L4YAML.Proofs.Scanner.BlockScalarIndentFloor
import all L4YAML.Proofs.Scanner.ScannerPlainContent
public meta import L4YAML.CapstoneAttr
open Lean Elab Command in
run_cmd do
  let names := [``FlowBlockResearch.DocEndOpen.emptyTraceStack,
    ``FlowBlockResearch.DocEndOpen.preprocess_base_events,
    ``FlowBlockResearch.DocEndOpen.route_of_preprocess,
    ``FlowBlockResearch.DocEndOpen.marker_payment,
    ``FlowBlockResearch.DocEndOpen.facts_of_marker,
    ``FlowBlockResearch.DocEndOpen.openWithZeroRoute,
    ``FlowBlockResearch.DocEndOpen.openAfterMarker]
  let mut checked : NameSet := {}
  for n in names do
    for a in (← liftCoreM (collectAxioms n)) do
      if [``propext,``Classical.choice,``Quot.sound].contains a then continue
      if checked.contains a then continue
      unless (← liftCoreM (L4YAML.replayBooleanAxiom a)) do
        throwError "Unvalidated axiom in {n}: {a}"
      checked := checked.insert a
  logInfo m!"Document-end opening axiom replay passed: {checked.toList.length} nonstandard claims independently checked"
