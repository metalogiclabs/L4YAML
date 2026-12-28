import Std

/- Paths through a deterministic unary sequence graph. Node numbers are local
   identities. No operation can observe a number except by comparing two visits. -/
namespace Orbit
structure Walk where
  v : Nat → Nat
  step : ∀ i j, v i = v j → v (i+1) = v (j+1)

def Same (k : Nat) (x y : Walk) : Prop :=
  ∀ m n, m ≤ k → n ≤ k → (x.v m = x.v n ↔ y.v m = y.v n)

-- j is the first repeated depth, i the earlier occurrence.
-- j=k+1, i=0 denotes no repeat within budget.
structure Code (k : Nat) where
  j : Nat
  i : Nat
  lt : i < j
  bound : j ≤ k+1
  sentinel : j = k+1 → i = 0

variable {k : Nat}
def Fits (x : Walk) (c : Code k) : Prop :=
  (∀ a b, a < b → b < c.j → x.v a ≠ x.v b) ∧
  (c.j ≤ k → x.v c.i = x.v c.j)

theorem existsCode (x : Walk) (k : Nat) : ∃ c : Code k, Fits x c := by
  induction k with
  | zero =>
    refine ⟨⟨1,0,by decide,by decide,fun _ => rfl⟩, ?_⟩
    simp only [Fits]
    constructor
    · intro a b h e
      omega
    · intro h
      omega
  | succ k ih =>
    obtain ⟨c,h,g⟩ := ih
    have b := c.bound
    by_cases d : c.j ≤ k
    · exact ⟨⟨c.j,c.i,c.lt,by omega,by omega⟩, h, fun _ => g d⟩
    have eq : c.j = k+1 := by omega
    by_cases hit : ∃ i, i < k+1 ∧ x.v i = x.v (k+1)
    · obtain ⟨i,hi,he⟩ := hit
      rw [eq] at h
      exact ⟨⟨k+1,i,hi,by omega,by omega⟩,h,fun _ => he⟩
    · refine ⟨⟨k+2,0,by omega,by omega,fun _ => rfl⟩, ?_⟩
      simp only [Fits]
      constructor
      · intro a z az hz e
        by_cases f : z < c.j
        · exact h a z az f e
        · have : z = k+1 := by omega
          subst z
          exact hit ⟨a,az,e⟩
      · intro h'
        omega

theorem early {x : Walk} {c : Code k} (h : Fits x c)
    {a b : Nat} (ha : a < c.j) (hb : b < c.j) (e : x.v a = x.v b) : a = b := by
  by_cases f : a < b
  · exact False.elim (h.1 a b f hb e)
  by_cases g : b < a
  · exact False.elim (h.1 b a g ha e.symm)
  omega

theorem unique {x : Walk} {c d : Code k} (h : Fits x c) (g : Fits x d) : c = d := by
  have bc := c.bound
  have bd := d.bound
  have e : c.j = d.j := by
    by_cases a : c.j < d.j
    · exact False.elim (g.1 _ _ c.lt a (h.2 (by omega)))
    by_cases a' : d.j < c.j
    · exact False.elim (h.1 _ _ d.lt a' (g.2 (by omega)))
    omega
  have f : c.i = d.i := by
    by_cases u : c.j ≤ k
    · apply early h c.lt (by have := d.lt; omega)
      exact (h.2 u).trans ((congrArg x.v e).trans (g.2 (by omega)).symm)
    · exact (c.sentinel (by omega)).trans (d.sentinel (by omega)).symm
  cases c; cases d; simp only at e f; cases e; cases f; rfl

theorem shift (x : Walk) (i j : Nat) (e : x.v i = x.v j) (a : Nat) :
    x.v (i+a) = x.v (j+a) := by
  induction a with
  | zero => exact e
  | succ a ih => exact x.step _ _ ih

theorem reduce {x : Walk} {c : Code k} (h : Fits x c) {n : Nat}
    (a : c.j ≤ n) (b : n ≤ k) : x.v n = x.v (c.i + (n-c.j)) := by
  have e := shift x _ _ (h.2 (Nat.le_trans a b)) (n-c.j)
  rw [show c.j + (n-c.j) = n by omega] at e
  exact e.symm

theorem sameCode {x y : Walk} {c : Code k} (h : Fits x c) (g : Fits y c)
    (m n : Nat) (hm : m ≤ k) (hn : n ≤ k) :
    x.v m = x.v n ↔ y.v m = y.v n := by
  have l := c.lt
  by_cases a : c.j ≤ m
  · rw [reduce h a hm, reduce g a hm]
    exact sameCode h g _ _ (by omega) hn
  by_cases b : c.j ≤ n
  · rw [reduce h b hn, reduce g b hn]
    exact sameCode h g _ _ hm (by omega)
  exact ⟨fun e => congrArg y.v (early h (by omega) (by omega) e),
         fun e => congrArg x.v (early g (by omega) (by omega) e)⟩
termination_by m+n
decreasing_by all_goals omega

noncomputable def code (k : Nat) (x : Walk) := (existsCode x k).choose
theorem correct (k : Nat) (x : Walk) : Fits x (code k x) := (existsCode x k).choose_spec

theorem exact_iff (k : Nat) (x y : Walk) : code k x = code k y ↔ Same k x y := by
  constructor
  · intro e
    exact sameCode (correct k x) (e.symm ▸ correct k y)
  · intro h
    let c := code k x
    have f : Fits x c := correct k x
    apply unique (x := y) _ (correct k y)
    change Fits y c
    have b := c.bound
    have l := c.lt
    exact ⟨fun i j a z e => f.1 i j a z ((h i j (by omega) (by omega)).mpr e),
      fun u => (h _ _ (by omega) u).mp (f.2 u)⟩

def next (c : Code k) (a : Nat) := if a+1 = c.j then c.i else a+1
def run (c : Code k) : Nat → Nat
  | 0 => 0
  | n+1 => next c (run c n)

def realize (c : Code k) : Walk :=
  ⟨run c, fun _ _ e => congrArg (next c) e⟩

theorem before (c : Code k) (a : Nat) (h : a < c.j) : run c a = a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [run,ih (by omega),next,ite_eq_right (by omega)]

theorem section_code (c : Code k) : code k (realize c) = c := by
  apply unique (correct _ _)
  constructor
  · intro a b l u
    change run c a ≠ run c b
    rw [before c a (by omega),before c b u]
    omega
  · intro _
    change run c c.i = run c c.j
    have l := c.lt
    rw [before c _ l]
    have e : run c c.j = next c (run c (c.j-1)) := by
      exact (congrArg (run c) (show c.j = c.j-1+1 by omega))
    rw [e,before c _ (by omega),next,ite_eq_left (by omega)]

-- Every sufficient record contains an injective copy of all the codes.
theorem minimum {R : Type} (r : Walk → R)
    (ok : ∀ x y, r x = r y → Same k x y) (a b : Code k)
    (e : r (realize a) = r (realize b)) : a = b := by
  have p := (exact_iff k _ _).mpr (ok _ _ e)
  rwa [section_code, section_code] at p

#print axioms exact_iff
#print axioms section_code
#print axioms minimum
end Orbit
