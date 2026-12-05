module
import all Research.FlowBlock.BlockCarrier
public meta import L4YAML.CapstoneAttr
open Lean Elab Command in
run_cmd do
  let names := [``FlowBlockResearch.BlockCarrier.seed,
    ``FlowBlockResearch.BlockCarrier.step,
    ``FlowBlockResearch.BlockCarrier.reachable,
    ``FlowBlockResearch.BlockCarrier.aligned,
    ``FlowBlockResearch.BlockCarrier.close,
    ``FlowBlockResearch.BlockCarrier.rootOrigin,
    ``FlowBlockResearch.BlockCarrier.seedRootOrigin]
  let mut checked : NameSet := {}
  for n in names do
    for a in (← liftCoreM (collectAxioms n)) do
      if [``propext,``Classical.choice,``Quot.sound].contains a then continue
      if checked.contains a then continue
      unless (← liftCoreM (L4YAML.replayBooleanAxiom a)) do
        throwError "Unvalidated axiom in {n}: {a}"
      checked := checked.insert a
  logInfo m!"Block carrier axiom replay passed: {checked.toList.length} nonstandard claims independently checked"
