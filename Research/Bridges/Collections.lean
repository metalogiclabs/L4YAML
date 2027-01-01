import LinkRepair

/- No scalar interning assumption and no cyclic comparison.
Each document has two separately constructed sequences and a repeated
reference to one of them. Observe sharing via the destination of one
step from the document root rather than comparing scalar contents. -/
namespace CollectionTest
open LinkRepair
def left := "[&a [x], [x], *a]"
def right := "[[x], &a [x], *a]"
def early := "[&a [x], *a, [x]]"

def destinations (x : String) : Option (List (Option Path)) := do
  let (_, [es]) ← LinkRepair.get x | none
  return [0,1,2].map fun i => walk es [] [.item i]

def l : List (Option Path) := [some [.item 0],some [.item 1],some [.item 0]]
def r : List (Option Path) := [some [.item 0],some [.item 1],some [.item 1]]
def e : List (Option Path) := [some [.item 0],some [.item 0],some [.item 2]]

set_option synthInstance.maxSize 4096
#eval [left,right,early].map (fun x => (x,destinations x,events x))

theorem fixtures :
    oldView left = oldView right ∧ oldView left = oldView early ∧
    destinations left = some l ∧ destinations right = some r ∧ destinations early = some e := by
  repeat' apply And.intro
  all_goals native_decide

/-- Even an arbitrary extra bit alongside the *whole* compatibility
record and validation event list cannot distinguish these three cases. -/
theorem more_than_one_bit {T : Type} (base : String → T)
    (ab : base left = base right) (ac : base left = base early)
    (bit : String → Bool) (decode : T → Bool → Option (List (Option Path)))
    (ha : decode (base left) (bit left) = some l)
    (hb : decode (base right) (bit right) = some r)
    (hc : decode (base early) (bit early) = some e) : False := by
  rw [← ab] at hb
  rw [← ac] at hc
  have neq : ∀ (i j k : Bool), i = j ∨ i = k ∨ j = k := by decide
  rcases neq (bit left) (bit right) (bit early) with h|h|h
  · rw [h,hb] at ha
    exact (by decide : some r ≠ some l) ha
  · rw [h,hc] at ha
    exact (by decide : some e ≠ some l) ha
  · rw [h,hc] at hb
    exact (by decide : some e ≠ some r) hb

theorem lower_bound (bit : String → Bool)
    (decode : (Option (List L4YAML.Proofs.Serialization.SerializationWellFormed.Event) × Option Docs) →
       Bool → Option (List (Option Path))) :
    ¬ ∀ x, decode (oldView x) (bit x) = destinations x := by
  intro h
  obtain ⟨ab,ac,hl,hr,he⟩ := fixtures
  exact more_than_one_bit oldView ab ac bit decode ((h _).trans hl) ((h _).trans hr) ((h _).trans he)

#print axioms fixtures
#print axioms more_than_one_bit
#print axioms lower_bound
end CollectionTest
