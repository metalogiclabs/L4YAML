import L4YAML.Algebra.Equivalence
import Orbit

namespace Witness
open L4YAML L4YAML.Algebra.Equivalence Orbit

def wrap (a : Option String) (v : YamlValue) : YamlValue :=
  .sequence .flow #[v] none a

def doc (outer : Bool) : YamlDocument :=
  let a := some "a"
  let inside := wrap (if outer then none else a) (.alias "a")
  let root := wrap (if outer then a else none) inside
  { value := root, anchors := #[("a", if outer then root else inside)] }

-- Composed *value* only. No assumption about preserved parser metadata.
theorem collision : (doc true).compose.value = (doc false).compose.value := by
  rfl

def model (outer : Bool) : Walk :=
  realize (k := 2) ⟨2,if outer then 0 else 1,by split <;> decide,by decide,by intro h; omega⟩

theorem first_query :
    Same 1 (model true) (model false) ∧ ¬ Same 2 (model true) (model false) := by
  constructor
  · intro i j a b
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> decide
  · intro h
    have e := (h 0 2 (by decide) (by decide)).mp rfl
    exact (by decide : (model false).v 0 ≠ (model false).v 2) e

theorem no_reader :
    ¬ ∃ f : YamlValue → Bool, ∀ b, f (doc b).compose.value = b := by
  rintro ⟨f,h⟩
  have e := h true
  rw [collision,h false] at e
  contradiction

-- A client can supply a reflexive symmetric relation without transitivity.
-- This is a contract countermodel, not a claim about the active parser.
def near : Bisimulation Nat where
  isBisim a b := a ≤ b+1 ∧ b ≤ a+1
  symm h := ⟨h.2,h.1⟩

theorem contract_gap :
    (∀ n, near.isBisim n n) ∧ near.isBisim 1 2 ∧ near.isBisim 2 3 ∧
      ¬ near.isBisim 1 3 := by
  unfold near
  simp
#print axioms collision
#print axioms first_query
#print axioms no_reader
#print axioms contract_gap
end Witness
