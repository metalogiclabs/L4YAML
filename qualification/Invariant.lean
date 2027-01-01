/- Adapted from heathsanchez/Minimal-Sufficient-Interface
   lean/BehaviouralCongruence.lean, b56fa8d7366d9c6fa8a079665ce12a2fe6a8aade.
MIT License

Copyright (c) 2026 Heath Sanchez

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
import Std
import Init.Data.List.Perm
import Lean.Elab.Tactic.Omega

namespace ScannerFuture
universe u v w

/-- A monoid acting on a state space.  We keep the laws explicit so this file
    depends only on Lean/Std, not Mathlib. -/
structure ActionMonoid (M : Type u) (X : Type v) where
  one : M
  mul : M → M → M
  act : M → X → X
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_act : ∀ x, act one x = x
  mul_act : ∀ a b x, act (mul a b) x = act a (act b x)

namespace BehaviouralCongruence

variable {M : Type u} {X : Type v} {O : Type w}
variable (A : ActionMonoid M X) (obs : X → O)

/-- Equality under every reachable future observation. -/
def BehEq (x y : X) : Prop :=
  ∀ m : M, obs (A.act m x) = obs (A.act m y)

/-- An equivalence relation is invariant when every reachable action preserves it. -/
def Invariant (R : X → X → Prop) : Prop :=
  ∀ m x y, R x y → R (A.act m x) (A.act m y)

/-- Observation compatibility means the relation never identifies states that
    the current protected observation already distinguishes. -/
def ObsCompatible (R : X → X → Prop) : Prop :=
  ∀ x y, R x y → obs x = obs y

/-- Behavioural equivalence is reflexive. -/
theorem behEq_refl (x : X) : BehEq A obs x x := by
  intro m
  rfl

/-- Behavioural equivalence is symmetric. -/
theorem behEq_symm {x y : X} (h : BehEq A obs x y) : BehEq A obs y x := by
  intro m
  exact (h m).symm

/-- Behavioural equivalence is transitive. -/
theorem behEq_trans {x y z : X}
    (hxy : BehEq A obs x y) (hyz : BehEq A obs y z) : BehEq A obs x z := by
  intro m
  exact (hxy m).trans (hyz m)

/-- Behavioural equivalence is contained in the observation kernel. -/
theorem behEq_obsCompatible : ObsCompatible obs (BehEq A obs) := by
  intro x y h
  simpa [A.one_act] using h A.one

/-- Behavioural equivalence is invariant under every reachable action. -/
theorem behEq_invariant : Invariant A (BehEq A obs) := by
  intro g x y h m
  simpa [A.mul_act] using h (A.mul m g)

/-- Behavioural equivalence is the greatest reachable-action-invariant relation
    contained in the observation kernel. -/
theorem greatest_invariant
    (R : X → X → Prop)
    (hInv : Invariant A R)
    (hObs : ObsCompatible obs R) :
    ∀ x y, R x y → BehEq A obs x y := by
  intro x y hxy m
  exact hObs (A.act m x) (A.act m y) (hInv m x y hxy)


end BehaviouralCongruence
end ScannerFuture
