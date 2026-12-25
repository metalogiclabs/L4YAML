import KeyContentComplete
import UnifiedFrontierGeneric
import Tests.Guards.Proofs.OwedSeedClosure
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.UnifiedFrontier
namespace L4YAML.Tests.Guards.UnifiedSection77

/-- The entire accepted-to-specified direction of Section 7.7, with no
outstanding scanner-acceptance or parser-shape hypotheses. -/
lemma forward_unconditional (input : String) :
    (∃ docs, parseYaml input = .ok docs) → ExactSurfaceLanguage input ∧ TraceWellFormed input :=
    forward_of_trace L4YAML.Tests.Guards.KeyContentComplete.traceAll_universal input

/-- Exactly the residual 34 scan and 3 shape obligations suffice for 7.7. -/
lemma exact37_suffice (hs : ∀ k, k ∈ scansOpen → ScansAt k)
    (hp : ∀ k, k ∈ shapeOpen → ShapeAt k) (input : String) :
    (∃ docs, parseYaml input = .ok docs) ↔ ExactSurfaceLanguage input ∧ TraceWellFormed input :=
    iff_from_open L4YAML.Tests.Guards.KeyContentComplete.traceAll_universal hs hp input

#print axioms forward_unconditional
#print axioms exact37_suffice
#eval scansOpen
#eval shapeOpen
#eval s!"leaves=97 paid={97-(scansOpen.length+shapeOpen.length)} open={scansOpen.length+shapeOpen.length} scans={47-scansOpen.length}/47 shape={49-shapeOpen.length}/49 trace=1/1"

open Lean Elab Command Meta in
run_cmd do
  let mut allowed : Array Name := #[]
  for d in [``L4YAML.Tests.Guards.KeyContentComplete.traceAll_universal,
            ``parse_iff_grammar_of_gap, ``iffGap_of_leaves, ``forward_of_trace,
            ``shapeProps, ``shapeBlocks] ++ (leafPayers.map Prod.snd) do
    allowed := allowed ++ (← liftCoreM (collectAxioms d))
  for d in [``forward_unconditional, ``exact37_suffice] do
    let ax ← liftCoreM (collectAxioms d)
    if ax.contains ``sorryAx then throwError "unvalidated proof {d}"
    let extra := ax.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do throwError "new dependencies: {extra}"
    logInfo m!"{d}: {ax.size} axioms, zero outside the already checked dependencies."

end L4YAML.Tests.Guards.UnifiedSection77
