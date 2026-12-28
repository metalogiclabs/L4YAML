import Std
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace Catalog

-- Masks in decreasing significance: whitespace, comment, anchor spelling,
-- numeric format, order, left value, right value, sharing.
def clients : List Nat := [255,63,94,30,14,6,7,7,15]
def base : List Nat := [255,63,94,30,14,6,7,15]
def joins : List Nat := base ++ [127,95,31]

def Valid (x : Nat) := x < 256 ∧ (x.testBit 0 = true → x.testBit 1 = x.testBit 2)
def Same (m x y : Nat) := ∀ i, m.testBit i = true → x.testBit i = y.testBit i
def Exact (m : Nat) (view : Nat → Nat → Prop) :=
  ∀ x y, Valid x → Valid y → (view x y ↔ Same m x y)

theorem together (a b x y : Nat) :
    Same (a ||| b) x y ↔ Same a x y ∧ Same b x y := by
  simp only [Same,Nat.testBit_or,Bool.or_eq_true]
  exact ⟨fun h => ⟨fun i e => h i (.inl e),fun i e => h i (.inr e)⟩,
    fun h i e => e.elim (h.1 i) (h.2 i)⟩

inductive Request : Nat → Prop where
  | single {m : Nat} : m ∈ clients → Request m
  | pair {m n : Nat} : Request m → Request n → Request (m ||| n)

theorem closure (m : Nat) : Request m ↔ m ∈ joins := by
  have sub : clients.all (fun i => joins.contains i) = true := by decide
  have closed : joins.all (fun i => joins.all (fun j => joins.contains (i ||| j))) = true := by decide
  simp only [List.all_eq_true,List.contains_iff_mem] at sub closed
  constructor
  · intro h
    induction h with
    | single a => exact sub _ a
    | pair _ _ a b => exact closed _ a _ b
  · intro h
    rcases List.mem_append.mp h with h | h
    · apply Request.single
      simp [base] at h
      simpa [clients] using h
    · simp at h
      rcases h with rfl | rfl | rfl
      · exact Request.pair (m:=63) (n:=94) (.single (by decide)) (.single (by decide))
      · exact Request.pair (m:=94) (n:=7) (.single (by decide)) (.single (by decide))
      · exact Request.pair (m:=30) (n:=7) (.single (by decide)) (.single (by decide))

-- Comparing the all-zero document with one axis toggled is always legal.
theorem probe (m i : Nat) :
    Same m 0 (2^i) ↔ m.testBit i = false := by
  simp [Same,Nat.testBit_two_pow]
  <;> grind

def signature (m : Nat) := ([0,3,4,6,5,7] : List Nat).map (Nat.testBit m)
theorem distinct {a b : Nat} (ha : a ∈ joins) (hb : b ∈ joins)
    (e : signature a = signature b) : a = b := by
  have h : joins.all (fun i => joins.all (fun j =>
    decide (signature i = signature j → i = j))) = true := by decide
  simp only [List.all_eq_true,decide_eq_true_eq] at h
  exact h _ ha _ hb e

-- Any exact catalog assigns different slots to all eleven masks.
theorem minimum (menu : List Nat) (sub : ∀ m, m ∈ menu → m ∈ joins) {I : Type} (view : I → Nat → Nat → Prop) (slot : Nat → I)
    (ok : ∀ m, m ∈ menu → Exact m (view (slot m)))
    (a b : Nat) (ha : a ∈ menu) (hb : b ∈ menu) (e : slot a = slot b) : a = b := by
  apply distinct (sub _ ha) (sub _ hb)
  unfold signature
  apply List.map_congr_left
  intro i hi
  have v : Valid (2^i) := by
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Valid <;> decide
  have z : Valid 0 := by unfold Valid; decide
  have h := ok a ha _ _ z v
  rw [e,probe] at h
  have g := ok b hb _ _ z v
  rw [probe] at g
  grind

theorem menus : (∀ m, m ∈ base → m ∈ joins) ∧ (∀ m, m ∈ joins → m ∈ joins) :=
  ⟨fun _ h => List.mem_append_left _ h, fun _ h => h⟩

-- With decoding allowed the original record supports every projection.
theorem one_record (m x y : Nat) (e : x = y) : Same m x y := by
  subst y; exact fun _ _ => rfl

theorem attainable (m : Nat) : Exact m (Same m) := fun _ _ _ _ => Iff.rfl

theorem counts :
    clients.eraseDups = base ∧ base.length = 8 ∧ joins.Nodup ∧ joins.length = 11 := by decide

def four (m : Nat) := ([0,3,4,6] : List Nat).map (Nat.testBit m)
theorem four_suffice :
    (base.map four).Nodup := by decide

-- Every possible comparison of two documents is monotone on the chain
-- source, raw, composed, ordered typed, content. Four strict transitions
-- need four different tests, independently of which documents are chosen.
theorem chain (x y : Nat) :
    (Same 255 x y → Same 63 x y) ∧ (Same 63 x y → Same 30 x y) ∧
    (Same 30 x y → Same 14 x y) ∧ (Same 14 x y → Same 6 x y) := by
  exact ⟨fun h => ((together 63 255 x y).mp h).1,
         fun h => ((together 30 63 x y).mp h).1,
         fun h => ((together 14 30 x y).mp h).1,
         fun h => ((together 6 14 x y).mp h).1⟩

theorem need_four {I : Type} (x y : I → Nat)
    (sep : ∀ a b, a ∈ base → b ∈ base → a ≠ b →
      ∃ t, ¬ (Same a (x t) (y t) ↔ Same b (x t) (y t))) :
    ∃ a b c d : I, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a,ha⟩ := sep 255 63 (by decide) (by decide) (by decide)
  obtain ⟨b,hb⟩ := sep 63 30 (by decide) (by decide) (by decide)
  obtain ⟨c,hc⟩ := sep 30 14 (by decide) (by decide) (by decide)
  obtain ⟨d,hd⟩ := sep 14 6 (by decide) (by decide) (by decide)
  have p := chain (x a) (y a)
  have q := chain (x b) (y b)
  have r := chain (x c) (y c)
  have s := chain (x d) (y d)
  exact ⟨a,b,c,d,by grind⟩
#print axioms minimum
#print axioms closure
#print axioms counts
#print axioms need_four
#print axioms four_suffice

-- For the two child collections an edit flips one Boolean value and
-- propagates to the other path precisely when the two collections coincide.
structure PairState where
  x : Bool
  y : Bool
  shared : Bool

def edit (p : PairState) (right : Bool) : PairState :=
  ⟨if !right || p.shared then !p.x else p.x,
   if right || p.shared then !p.y else p.y, p.shared⟩

def see (p : PairState) (w : List Bool) :=
  let q := w.foldl edit p
  (q.x,q.y)

theorem edit_iff (p q : PairState) :
    (∀ w, see p w = see q w) ↔ p = q := by
  constructor
  · intro h
    have a := h []
    have b := h [false]
    cases p with
    | mk x y s =>
      cases q with
      | mk u v t =>
        simp [see, edit] at a b
        obtain ⟨rfl,rfl⟩ := a
        cases s <;> cases t <;> cases y <;> simp_all
  · rintro rfl w; rfl
#print axioms edit_iff
end Catalog
