import GrammarDanglingClosure
import GrammarTrailingClosure
import NodePropertyAtStep
import UndefinedAliasAtStep
import GrammarFullPreprocessTab
import GrammarHistorySelection
import StreamFresh
import StreamLanding
import StreamGuardSource
import GrammarStreamClosure
import Section77Residual
import UniversalParserPaid
import CompleteParserCensus
import KeyContentComplete
open Lean Elab Command
open L4YAML
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.StreamCensus97
/- Exact upstream leaf census rerun on the original payer list plus the
actual proved shapes.27, .28 and .41, plus unconditional trace and the stream-derived scanner proofs, without changing upstream guards. -/
open Meta in
run_cmd do
  let payers := leafPayers ++ [("scans.36", ``L4YAML.Tests.Guards.GrammarDanglingClosure.leaf36_universal),("scans.30", ``L4YAML.Tests.Guards.GrammarTrailingClosure.leaf30_universal),("scans.19", ``L4YAML.Tests.Guards.NodePropertyAtStep.leaf19_universal),("scans.41", ``L4YAML.Tests.Guards.UndefinedAliasAtStep.leaf41_universal), ("scans.0", ``L4YAML.Tests.Guards.GrammarFullPreprocessTab.scan0), ("scans.25", ``L4YAML.Tests.Guards.GrammarHistorySelection.scan25), ("scans.26", ``L4YAML.Tests.Guards.GrammarHistorySelection.scan26), ("scans.1", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt1), ("scans.2", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt2), ("scans.3", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt3), ("scans.4", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt4), ("scans.5", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt5), ("scans.6", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt6), ("scans.7", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt7), ("scans.12", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt12), ("scans.14", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt14), ("scans.16", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt16), ("scans.17", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt17), ("scans.18", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt18), ("scans.20", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt20), ("scans.21", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt21), ("scans.22", ``L4YAML.Tests.Guards.StreamLanding.scansAt22), ("scans.23", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt23), ("scans.24", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt24), ("scans.32", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt32), ("scans.34", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt34), ("scans.35", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt35), ("scans.38", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt38), ("scans.40", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt40), ("scans.42", ``L4YAML.Tests.Guards.StreamLast.scansAt42), ("scans.44", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt44), ("scans.45", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt45), ("scans.46", ``L4YAML.Tests.Guards.StreamGuardSource.scansAt46), ("scans.33", ``L4YAML.Tests.Guards.GrammarStreamClosure.scansAt33), ("shape.27", ``L4YAML.Tests.Guards.UniversalShape27.shape27), ("shape.28", ``L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_28), ("shape.41", ``L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_41), ("shape.30", ``L4YAML.Tests.Guards.CompleteParserCensus.shapeAt_30), ("shape.36", ``L4YAML.Tests.Guards.CompleteParserCensus.shapeAt_36), ("trace", ``L4YAML.Tests.Guards.KeyContentComplete.traceAll_universal)]
  let expected := "leaves=97 paid=97 open=0 refuted=0 scans=47/47 shape=49/49 trace=1/1"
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

open L4YAML.Tests.Guards.Section77Residual
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Scanner
open L4YAML.TokenParser

/-- All original 97 obligations, including the final native refusal,
are discharged. This is the original unconditional universal capstone. -/
theorem section77 : Section77 := by
  apply StreamCensus96.section77.mpr
  intro k hk
  have he : k=36 := by
    have hr : StreamCensus96.residual=[36] := by decide
    simpa [hr] using hk
  subst k
  exact GrammarDanglingClosure.leaf36_universal

theorem parse_iff_grammar (input : String) :
    (∃ docs, parseYaml input=.ok docs) ↔ ExactSurfaceLanguage input ∧ TraceWellFormed input :=
  section77 input

open Meta in
run_cmd do
  let ax ← liftCoreM (collectAxioms ``parse_iff_grammar)
  let baseline ← liftCoreM (collectAxioms ``StreamCensus96.section77)
  unless ax.size == 78 do throwError "Unexpected axiom count: {ax.size}"
  if ax.contains ``sorryAx then throwError "Universal capstone depends on sorryAx"
  let added := ax.filter fun n => !baseline.contains n
  let removed := baseline.filter fun n => !ax.contains n
  unless added.isEmpty && removed.isEmpty do
    throwError "Capstone axiom set changed: added={added}, removed={removed}"
  logInfo m!"UNIVERSAL SECTION 7.7 CLOSED: exact axiom set unchanged ({ax.size}); no admitted proofs"

#print axioms parse_iff_grammar
end L4YAML.Tests.Guards.StreamCensus97
