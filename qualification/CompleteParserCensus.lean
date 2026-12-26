import UniversalParserPaid
import ActualTripleSeparation
open Lean Elab Command
open L4YAML
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.ActualTripleSeparation
namespace L4YAML.Tests.Guards.CompleteParserCensus
/- Exact original payer list plus all five independently proved parser shape leaves. -/

theorem shapeAt_30 : ShapeAt 30 := actual_last_two.1
theorem shapeAt_36 : ShapeAt 36 := actual_last_two.2
open Meta in
run_cmd do
  let payers := leafPayers ++ [("shape.27", ``L4YAML.Tests.Guards.UniversalShape27.shape27), ("shape.28", ``L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_28), ("shape.41", ``L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_41), ("shape.30", ``shapeAt_30), ("shape.36", ``shapeAt_36)]
  let expected := "leaves=97 paid=62 open=35 refuted=0 scans=13/47 shape=49/49 trace=0/1"
  let env ← getEnv
  let some (.inductInfo ii) := env.find? ``ScanError | throwError "IffGapCensus: no `ScanError`"
  let n := ii.ctors.length
  if n != errorCtors then
    throwError "IffGapCensus: `errorCtors` is {errorCtors}, `ScanError` has {n} constructors"
  let ks := List.range n
  let leaves : List (String × String × Expr) :=
    ks.map (fun k => (s!"scans.{k}", "scans", mkApp (mkConst ``ScansAt) (mkNatLit k))) ++
    [("shape.props", "shape", mkConst ``ShapeProps), ("shape.blocks", "shape", mkConst ``ShapeBlocks)] ++
    ks.map (fun k => (s!"shape.{k}", "shape", mkApp (mkConst ``ShapeAt) (mkNatLit k))) ++
    [("trace", "trace", mkConst ``TraceAll)]
  let stated (tag : String) (l : String) (d : Name) (neg : Bool) : CommandElabM Unit := do
    let some (_, _, p) := leaves.find? (·.1 == l) | throwError "IffGapCensus: `{l}` is not a leaf"
    let some ci := env.find? d | throwError "IffGapCensus: {tag} `{d}` of `{l}` is not declared"
    let want := if neg then mkApp (mkConst ``Not) p else p
    unless ← liftTermElabM (isDefEq ci.type want) do
      throwError "IffGapCensus: {tag} `{d}` does not state `{l}`"
    if (← liftCoreM (collectAxioms d)).contains ``sorryAx then
      throwError "IffGapCensus: {tag} `{d}` of `{l}` depends on `sorryAx`"
  for (l, d) in payers do stated "payer" l d false
  for (l, d) in leafRefuters do stated "refuter" l d true
  if let some (l, _) := payers.find? fun (l, _) => leafRefuters.any (·.1 == l) then
    throwError "IffGapCensus: `{l}` is both paid and refuted"
  let paidOf (leg : String) := (leaves.filter fun (l, g, _) => g == leg && payers.any (·.1 == l)).length
  let ofLeg (leg : String) := (leaves.filter (·.2.1 == leg)).length
  let paid := (leaves.filter fun (l, _, _) => payers.any (·.1 == l)).length
  let refuted := (leaves.filter fun (l, _, _) => leafRefuters.any (·.1 == l)).length
  let per := " ".intercalate (["scans", "shape", "trace"].map fun g => s!"{g}={paidOf g}/{ofLeg g}")
  let got := s!"leaves={leaves.length} paid={paid} open={leaves.length - paid} refuted={refuted} {per}"
  if got != expected then
    throwError "IffGapCensus leaves moved.\nexpected: {expected}\ngot:      {got}"

  logInfo got

end L4YAML.Tests.Guards.CompleteParserCensus
