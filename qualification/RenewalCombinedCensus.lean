import NoBlockCloseAtStep
import QuoteLexicalAtStep
import PropertyLexicalAtStep
import TagEscapeAtStep
import QuoteMarkerAtStep
import ColonLineAtStep
import FlowEntryAtStep
import BlockScalarAcceptAtStep
import ScalarFloorAtStep
import UnexpectedCharAtStep
import UniversalParserPaid
import CompleteParserCensus
import KeyContentComplete
open Lean Elab Command
open L4YAML
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.RenewalCombinedCensus
/- Exact upstream leaf census rerun on the original payer list plus the
actual proved shapes.27, .28 and .41, plus unconditional trace, without changing upstream guards. -/
open Meta in
run_cmd do
  let payers := leafPayers ++ [("shape.27", ``L4YAML.Tests.Guards.UniversalShape27.shape27), ("shape.28", ``L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_28), ("shape.41", ``L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_41), ("shape.30", ``L4YAML.Tests.Guards.CompleteParserCensus.shapeAt_30), ("shape.36", ``L4YAML.Tests.Guards.CompleteParserCensus.shapeAt_36), ("trace", ``L4YAML.Tests.Guards.KeyContentComplete.traceAll_universal), ("scans.33", ``L4YAML.Tests.Guards.GrammarRenewalStreamRun.leaf33_universal), ("scans.16", ``L4YAML.Tests.Guards.NoBlockCloseAtStep.leaf16_universal), ("scans.17", ``L4YAML.Tests.Guards.NoBlockCloseAtStep.leaf17_universal), ("scans.18", ``L4YAML.Tests.Guards.NoBlockCloseAtStep.leaf18_universal), ("scans.21", ``L4YAML.Tests.Guards.NoBlockCloseAtStep.leaf21_universal), ("scans.2", ``L4YAML.Tests.Guards.QuoteLexicalAtStep.leaf2_universal), ("scans.3", ``L4YAML.Tests.Guards.GrammarRenewalQuote.leaf3_universal), ("scans.4", ``L4YAML.Tests.Guards.GrammarRenewalQuote.leaf4_universal), ("scans.5", ``L4YAML.Tests.Guards.GrammarRenewalQuote.leaf5_universal), ("scans.6", ``L4YAML.Tests.Guards.GrammarRenewalQuote.leaf6_universal), ("scans.23", ``L4YAML.Tests.Guards.QuoteLexicalAtStep.leaf23_universal), ("scans.44", ``L4YAML.Tests.Guards.PropertyLexicalAtStep.leaf44_universal), ("scans.45", ``L4YAML.Tests.Guards.PropertyLexicalAtStep.leaf45_universal), ("scans.46", ``L4YAML.Tests.Guards.PropertyLexicalAtStep.leaf46_universal), ("scans.7", ``L4YAML.Tests.Guards.PropertyLexicalAtStep.leaf7_universal), ("scans.12", ``L4YAML.Tests.Guards.PropertyLexicalAtStep.leaf12_universal), ("scans.38", ``L4YAML.Tests.Guards.TagEscapeAtStep.leaf38_universal), ("scans.14", ``L4YAML.Tests.Guards.QuoteMarkerAtStep.leaf14_universal), ("scans.35", ``L4YAML.Tests.Guards.ColonLineAtStep.leaf35_universal), ("scans.34", ``L4YAML.Tests.Guards.FlowEntryAtStep.leaf34_universal), ("scans.40", ``L4YAML.Tests.Guards.BlockScalarAcceptAtStep.leaf40_universal), ("scans.20", ``L4YAML.Tests.Guards.ScalarFloorAtStep.leaf20_universal), ("scans.1", ``L4YAML.Tests.Guards.UnexpectedCharAtStep.leaf1_universal)]
  let expected := "leaves=97 paid=86 open=11 refuted=0 scans=36/47 shape=49/49 trace=1/1"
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

end L4YAML.Tests.Guards.RenewalCombinedCensus
