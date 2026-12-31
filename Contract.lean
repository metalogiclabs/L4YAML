import Tests.Guards.Proofs.Section77
import L4YAML.Output.Events
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Events
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Tests.Guards.Section77

def accepts (s : String) : Prop := ∃ docs, parseYaml s = .ok docs
def spec77 (s : String) : Prop := ExactSurfaceLanguage s ∧ TraceWellFormed s

theorem baseline (s : String) : accepts s ↔ spec77 s := parse_iff_grammar s

-- Matched edits to both sides survive the same equivalence check.
theorem permit (s bad : String) :
    (accepts s ∨ s = bad) ↔ (spec77 s ∨ s = bad) := or_congr (baseline s) Iff.rfl
theorem forbid (s good : String) :
    (accepts s ∧ s ≠ good) ↔ (spec77 s ∧ s ≠ good) := and_congr (baseline s) Iff.rfl
theorem vacuous (s : String) : accepts s ↔ (spec77 s ∧ (TraceWellFormed s ∨ True)) :=
  (baseline s).trans ⟨fun h => ⟨h,Or.inr trivial⟩, And.left⟩
theorem weakened (s : String) : accepts s → (spec77 s ∨ True) := fun _ => Or.inr trivial

def accepted (s : String) : Bool := (parseYaml s).isOk
theorem link (s : String) : accepted s = true ↔ accepts s := by
  unfold accepted accepts
  cases parseYaml s <;> simp <;> rfl

theorem aliasRejected : ¬ spec77 "*x" := by
  intro h
  have no : accepted "*x" ≠ true := by native_decide
  exact no ((link _).mpr ((baseline _).mpr h))

theorem anchoredAccepted : spec77 "[&x a, *x]" := by
  apply (baseline _).mp
  apply (link _).mp
  native_decide

#print axioms baseline
#print axioms permit
#print axioms forbid
#print axioms weakened
#print axioms aliasRejected
#print axioms anchoredAccepted

def main : IO Unit := do
  for s in ["*x", "[&x a, *x]", "[*x, &x a]", "--- &x a\n--- *x\n", "[&x a, &x b, *x]", "!h!x v", "%TAG !h! tag:example.org,2000:\n--- !h!x v", "a: 1\na: 2\n", "a\n", "--- a\n", "a\n...\n", "--- a\n...\n"] do
    IO.println s!"PROBE {repr s} parse={accepted s} events={(streamToEvents s).isOk}"
