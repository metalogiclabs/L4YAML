import Negative
import Research.Bridges.SourceCheck
open L4YAML L4YAML.TokenParser EntryOrder
namespace Combined
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4000000
lemma full : ∀ m n k, (fixed (text m n k)).toOption =
    some (expected m n k) := by native_decide
lemma old_exact : ∀ m n k, ((parseYaml (text m n k)).toOption =
    some (expected m n k) ↔ n.val ≠ 0) := by native_decide
lemma repaired_fragment : SourceBoundary.Correct SourceBoundary.fragment fixed := by
  rintro s _ ds ⟨m,n,k,rfl,rfl⟩
  have e := full m n k
  cases h : fixed (text m n k) with
  | error a => rw [h] at e; contradiction
  | ok d =>
    rw [h] at e
    exact congrArg Except.ok (Option.some.inj e)
open SourceCheck
def ok (t : Form) := (fixed (spell t)).toOption = some (meaning t).1.toArray
lemma intact : ∀ t : Form, ok t := by
  have s : ∀ i, ok (.single i) := by unfold ok; native_decide
  have d : ∀ i j, ok (.pair i j) := by unfold ok; native_decide
  have b : ∀ i n p, ok (.binding i n p) := by unfold ok; native_decide
  intro t
  cases t with
  | single i => exact s i
  | pair i j => exact d i j
  | binding i n p => exact b i n p
#print axioms full
#print axioms old_exact
#print axioms repaired_fragment
#print axioms intact
end Combined
