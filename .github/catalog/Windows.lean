import Orbit
namespace Windows
open Orbit

-- One operation, move to the child. At every reachable point the receiver
-- can ask whether following another d edges returns here, for d ≤ k.
def EqAt (k : Nat) (x y : Walk) : Prop :=
  ∀ m d, d ≤ k → (x.v m = x.v (m+d) ↔ y.v m = y.v (m+d))

def advance (x : Walk) : Walk :=
  ⟨fun n => x.v (n+1),fun i j e => x.step (i+1) (j+1) e⟩

theorem congruent {k : Nat} {x y : Walk} (h : EqAt k x y) :
    EqAt k (advance x) (advance y) := by
  intro m d b
  change x.v (m+1) = x.v (m+d+1) ↔ y.v (m+1) = y.v (m+d+1)
  rw [show m+d+1=m+1+d by omega]
  exact h _ _ b

theorem coarsest (R : Walk → Walk → Prop)
    (stable : ∀ x y, R x y → R (advance x) (advance y))
    (k : Nat) (reads : ∀ x y, R x y → ∀ d, d ≤ k → (x.v 0 = x.v d ↔ y.v 0 = y.v d))
    (x y : Walk) (h : R x y) : EqAt k x y := by
  intro m d b
  induction m generalizing x y with
  | zero => simpa using reads x y h d b
  | succ m ih =>
    have e := ih _ _ (stable x y h)
    change x.v (m+1) = x.v (m+d+1) ↔ y.v (m+1) = y.v (m+d+1) at e
    rw [show m+1+d=m+d+1 by omega]
    exact e

def ring (p : Nat) : Walk where
  v n := n % p
  step i j e := by
    rw [Nat.add_mod, Nat.add_mod j, e]

theorem short (p m d : Nat) (hd : d < p) :
    (ring p).v m = (ring p).v (m+d) ↔ d = 0 := by
  change m%p=(m+d)%p ↔ _
  rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
  have b := Nat.mod_lt m (show 0 < p by omega)
  by_cases u : m%p+d < p
  · rw [Nat.mod_eq_of_lt u]
    omega
  · have h : p ≤ m%p+d := by omega
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show m%p+d-p < p by omega)]
    omega

theorem strict (k l : Nat) (a : k < l) :
    EqAt k (ring (k+1)) (ring (k+2)) ∧ ¬ EqAt l (ring (k+1)) (ring (k+2)) := by
  constructor
  · intro m d h
    exact (short (k+1) m d (by omega)).trans (short (k+2) m d (by omega)).symm
  · intro h
    have e : (ring (k+1)).v 0 = (ring (k+1)).v (0+(k+1)) := by simp [ring]
    have z := (short (k+2) 0 (k+1) (by omega)).mp ((h 0 (k+1) a).mp e)
    omega

-- Every exact catalog must have at least one distinct index per natural.
theorem unbounded {I : Type} (view : I → Walk → Walk → Prop) (use : Nat → I)
    (ok : ∀ k x y, view (use k) x y ↔ EqAt k x y) :
    ∀ a b, use a = use b → a = b := by
  have separate (k l : Nat) (h : k < l) : use k ≠ use l := by
    intro e
    obtain ⟨p,q⟩ := strict k l h
    have r := (ok k _ _).mpr p
    rw [e] at r
    exact q ((ok l _ _).mp r)
  intro a b e
  by_cases h : a < b
  · exact False.elim (separate _ _ h e)
  by_cases g : b < a
  · exact False.elim (separate _ _ g e.symm)
  omega

-- One common sufficient representation if extra distinctions are allowed.
def periods (x : Walk) (m d : Nat) := x.v m = x.v (m+d)
theorem joint (x y : Walk) : periods x = periods y ↔ ∀ k, EqAt k x y := by
  constructor
  · intro h k m d _
    exact Iff.of_eq (congrFun (congrFun h m) d)
  · intro h
    funext m d
    exact propext (h d m d (Nat.le_refl _))
#print axioms congruent
#print axioms coarsest
#print axioms strict
#print axioms unbounded
#print axioms joint
end Windows
