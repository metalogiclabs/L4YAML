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

-- Block j contains j possible targets. Reserve rank 0 for no return.
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]; exact Nat.le_refl _
    have := ih (by omega)
    rw [tri]; omega

def rank (c : Code k) := if c.j = k+1 then 0 else tri (c.j-1) + c.i + 1

theorem bounds (c : Code k) (h : c.j ≤ k) :
    tri (c.j-1) < rank c ∧ rank c ≤ tri c.j := by
  have l := c.lt
  have eq : tri ((c.j-1)+1) = tri (c.j-1) + ((c.j-1)+1) := rfl
  rw [show c.j-1+1 = c.j by omega] at eq
  rw [rank,ite_eq_right (by omega)]
  omega

theorem inj (a b : Code k) (h : rank a = rank b) : a = b := by
  have ba := a.bound
  have bb := b.bound
  have j : a.j = b.j := by
    by_cases ha : a.j = k+1
    · have z : rank a = 0 := by rw [rank,ite_eq_left ha]
      by_cases he : b.j = k+1
      · omega
      have := bounds b (by omega)
      omega
    by_cases hb : b.j = k+1
    · have ra := bounds a (by omega)
      have z : rank b = 0 := by rw [rank,ite_eq_left hb]
      omega
    have ra := bounds a (by omega)
    have rb := bounds b (by omega)
    by_cases u : a.j < b.j
    · have := mono (show a.j ≤ b.j-1 by omega)
      omega
    by_cases v : b.j < a.j
    · have := mono (show b.j ≤ a.j-1 by omega)
      omega
    omega
  have i : a.i = b.i := by
    by_cases z : a.j = k+1
    · exact (a.sentinel z).trans (b.sentinel (by omega)).symm
    simp only [rank, j, ite_eq_right (show b.j ≠ k+1 by omega)] at h
    omega
  cases a; cases b; simp only at j i; cases j; cases i; rfl

theorem place (n k : Nat) (p : 0 < n) (h : n ≤ tri k) :
    ∃ j, 0 < j ∧ j ≤ k ∧ tri (j-1) < n ∧ n ≤ tri j := by
  induction k with
  | zero => simp [tri] at h; omega
  | succ k ih =>
    by_cases b : n ≤ tri k
    · obtain ⟨j,l,u,r⟩ := ih b
      exact ⟨j,l,by omega,r⟩
    exact ⟨k+1,by omega,by omega,by simpa using (show tri k < n by omega),h⟩

theorem range_exact (k n : Nat) :
    (∃ x : Walk, rank (code k x) = n) ↔ n ≤ tri k := by
  constructor
  · rintro ⟨x,rfl⟩
    let c := code k x
    change rank c ≤ tri k
    have b := c.bound
    by_cases e : c.j = k+1
    · rw [rank,ite_eq_left e]; omega
    exact Nat.le_trans (bounds c (by omega)).2 (mono (by omega))
  · intro h
    by_cases z : n = 0
    · let c : Code k := ⟨k+1,0,by omega,by omega,fun _ => rfl⟩
      exact ⟨realize c,by rw [section_code,rank,ite_eq_left (show c.j = k+1 from rfl),z]⟩
    obtain ⟨j,l,u,p,b⟩ := place n k (by omega) h
    have eq : tri ((j-1)+1) = tri (j-1) + ((j-1)+1) := rfl
    rw [show j-1+1 = j by omega] at eq
    let c : Code k := ⟨j,n-tri (j-1)-1,by omega,by omega,by omega⟩
    refine ⟨realize c,?_⟩
    rw [section_code,rank,ite_eq_right (show c.j ≠ k+1 from show j ≠ k+1 by omega)]
    change tri (j-1) + (n-tri (j-1)-1) + 1 = n
    omega

#print axioms range_exact
#print axioms inj

-- Distinct operational semantics, equivalent information requirement.
-- Initially unmarked. Mark one visited node, then read at another visit.
def shared (x : Walk) (i j : Nat) : Bool := decide (x.v i = x.v j)
def localEdit (i j : Nat) : Bool := decide (i = j)

theorem shared_iff (k : Nat) (x y : Walk) :
    (∀ i j, i ≤ k → j ≤ k → shared x i j = shared y i j) ↔
      code k x = code k y := by
  rw [exact_iff]
  simp only [Same, shared, decide_eq_decide]

theorem policy_split (x : Walk) (k : Nat) :
    (∃ i j, i ≤ k ∧ j ≤ k ∧ shared x i j ≠ localEdit i j) ↔ (code k x).j ≤ k := by
  have f := correct k x
  have l := (code k x).lt
  constructor
  · rintro ⟨i,j,a,b,e⟩
    by_cases u : (code k x).j ≤ k
    · exact u
    exfalso
    apply e
    simp only [localEdit,shared,decide_eq_decide]
    exact ⟨fun h => early f (by omega) (by omega) h, fun h => congrArg x.v h⟩
  · intro b
    refine ⟨_,_,Nat.le_trans (Nat.le_of_lt l) b,b,?_⟩
    simp [shared,localEdit,f.2 b,Nat.ne_of_lt l]
#print axioms shared_iff
#print axioms policy_split

end Orbit

namespace Binding
-- n nested unary collections, the outermost anchored at depth 0.
-- Openings are recorded in increasing depth order. All use the same name.
-- The final alias follows the whole nest. A target at depth d has n-1-d
-- unary wrappers before the empty sequence. Observations are lengths and
-- successful child steps. No cycle policy is involved.
structure Nest (n : Nat) where
  depth : Fin n
  events : List Nat
  first : events.head? = some 0
  last : events.getLast? = some depth.val
  ordered : events.Pairwise (· < ·)

variable {n : Nat}
def start (x : Nest n) := x.events.getLast?
def finish (x : Nest n) := x.events.reverse.getLast?
def query (x : Nest n) (steps : Nat) := steps + x.depth.val < n

theorem finish_loses (x : Nest n) : finish x = some 0 := by
  simpa [finish] using x.first

theorem start_exact (x y : Nest n) :
    start x = start y ↔ ∀ steps, query x steps ↔ query y steps := by
  unfold start query
  rw [x.last, y.last, Option.some.injEq]
  constructor
  · intro h steps; rw [h]
  · intro h
    have a := h (n-1-x.depth.val)
    have b := h (n-1-y.depth.val)
    have hx := x.depth.isLt
    have := y.depth.isLt
    omega

def exampleAt (d : Fin n) : Nest n := by
  by_cases h : d.val = 0
  · exact ⟨d,[0],rfl,by simp [h],by simp⟩
  · exact ⟨d,[0,d.val],rfl,rfl,by simp <;> omega⟩

-- At least n different supplementary labels if the completion-order
-- result is the only other information available. Depth itself suffices.
theorem lower {R : Type} (tag : Nest n → R)
    (ok : ∀ x y, finish x = finish y → tag x = tag y →
      ∀ steps, query x steps ↔ query y steps)
    (a b : Fin n) (e : tag (exampleAt a) = tag (exampleAt b)) : a = b := by
  have h := (start_exact _ _).mpr (ok _ _ ((finish_loses _).trans
    (finish_loses _).symm) e)
  unfold start at h
  rw [(exampleAt a).last,(exampleAt b).last, Option.some.injEq] at h
  have same (d : Fin n) : (exampleAt d).depth = d := by
    unfold exampleAt
    split <;> rfl
  rw [same,same] at h
  exact Fin.ext h

theorem upper (x y : Nest n) :
    x.depth = y.depth ↔ ∀ steps, query x steps ↔ query y steps := by
  rw [← start_exact]
  unfold start
  rw [x.last,y.last,Option.some.injEq]
  exact ⟨fun e => congrArg Fin.val e, Fin.ext⟩

#print axioms finish_loses
#print axioms upper
#print axioms lower
end Binding
