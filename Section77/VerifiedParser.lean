import StreamCensus97
import DirectSection77
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Tests.Guards
theorem L4YAML.Section77.parse_iff_grammar :
    ∀ input : String, (∃ docs, parseYaml input = .ok docs) ↔
      ExactSurfaceLanguage input ∧ TraceWellFormed input :=
  DirectSection77.parse_iff_grammar
open Lean Elab Command
run_cmd do
  let old ← liftCoreM (collectAxioms ``StreamCensus97.parse_iff_grammar)
  let new ← liftCoreM (collectAxioms ``L4YAML.Section77.parse_iff_grammar)
  unless old.size == new.size && new.all (old.contains ·) do throwError "axiom mismatch"
  unless new.size == 3 && new.contains ``propext && new.contains ``Classical.choice && new.contains ``Quot.sound do
    throwError "unexpected axioms: {new}"
  logInfo m!"Direct proof matched all {new.size} axiom dependencies"
#print L4YAML.Section77.parse_iff_grammar
#print axioms L4YAML.Section77.parse_iff_grammar
