module
import all Research.FlowBlock.Depth0QuestionPark
import all L4YAML.Proofs.Production.StreamAccum
import all L4YAML.Proofs.Production.StructureProduction
import all L4YAML.Proofs.Production.ScalarProduction
import all L4YAML.Proofs.Scanner.ScannerProofs
public meta import L4YAML.CapstoneAttr
open Lean Elab Command in
run_cmd do
  let names := [``FlowBlockResearch.Depth0QuestionPark.map_width_agreement,
    ``FlowBlockResearch.Depth0QuestionPark.question_park]
  let expected : List String := ["_private.L4YAML.Proofs.Production.StreamAccum.0.L4YAML.Proofs.StreamAccum.dispatchBlockKey_full_prod._native.native_decide.ax_1_2",
    "_private.L4YAML.Proofs.Production.StreamAccum.0.L4YAML.Proofs.StreamAccum.dispatchBlockKey_full_prod._native.native_decide.ax_1_3"]
  let mut checked : NameSet := {}
  for n in names do
    for a in (← liftCoreM (collectAxioms n)) do
      if [``propext,``Classical.choice,``Quot.sound].contains a then continue
      unless expected.contains a.toString do
        throwError "Unexpected nonstandard axiom in {n}: {a}"
      if checked.contains a then continue
      unless (← liftCoreM (L4YAML.replayBooleanAxiom a)) do
        throwError "Unvalidated axiom in {n}: {a}"
      checked := checked.insert a
      logInfo m!"Independently replayed {a}"
  unless checked.toList.length == 2 do
    throwError "Expected exactly two inherited claims, got {checked.toList.length}"
  logInfo m!"Question park axiom replay passed: {checked.toList.length} nonstandard claims independently checked"
