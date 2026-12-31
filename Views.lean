import L4YAML.Output.Events
import Lean.Data.Json
open L4YAML L4YAML.Events L4YAML.TokenParser

inductive View where
  | presentation | serialization | representation
  deriving DecidableEq
open View

-- A receiver's exact equality relation, not the amount of storage it uses.
def Exact {X I : Type} (R : View → X → X → Prop) (assign : View → I)
    (test : I → X → X → Prop) := ∀ v x y, test (assign v) x y ↔ R v x y

-- Two observable splits suffice, even if the rest of the domain is unrestricted.
theorem minimum {X I : Type} (R : View → X → X → Prop)
    (assign : View → I) (test : I → X → X → Prop) (ok : Exact R assign test)
    (a b c : X) (p : ¬ R presentation a b)
    (s : R serialization a b) (r : R representation a b)
    (q : ¬ R serialization a c) (t : R representation a c) :
    ∀ i j, assign i = assign j → i = j := by
  have ps : assign presentation ≠ assign serialization := by
    intro e
    apply p
    apply (ok _ _ _).mp
    rw [e]
    exact (ok _ _ _).mpr s
  have pr : assign presentation ≠ assign representation := by
    intro e
    apply p
    apply (ok _ _ _).mp
    rw [e]
    exact (ok _ _ _).mpr r
  have sr : assign serialization ≠ assign representation := by
    intro e
    apply q
    apply (ok _ _ _).mp
    rw [e]
    exact (ok _ _ _).mpr t
  intro i j e
  cases i <;> cases j <;> first | rfl | exact (ps e).elim | exact (pr e).elim | exact (sr e).elim | exact (ps e.symm).elim | exact (pr e.symm).elim | exact (sr e.symm).elim

theorem sufficient {X : Type} (R : View → X → X → Prop) : Exact R id R :=
  fun _ _ _ => Iff.rfl

-- One shared record also suffices with view-specific decoding.
theorem shared {X A B C : Type} (p : X → A) (s : X → B) (r : X → C) :
    ∃ enc : X → A × B × C, ∀ x, (enc x).1 = p x ∧
      (enc x).2.1 = s x ∧ (enc x).2.2 = r x :=
  ⟨fun x => (p x, s x, r x), fun _ => ⟨rfl, rfl, rfl⟩⟩

-- Only for the untagged, flat, distinct string-key fixtures used below.
def graph (src : String) : Option (List (String × String)) := do
  let .ok (.mapping _ pairs _ _) := parseYamlSingle src | none
  let mut out : List (String × String) := []
  for (k,v) in pairs do
    let .scalar a := k | return ← none
    let .scalar b := v | return ← none
    out := (a.content,b.content) :: out
  return out.mergeSort (fun a b => decide (a.1 ≤ b.1))

def events (src : String) : Option String :=
  match streamToEvents src with
  | .ok e => some e
  | .error _ => none

def obs : View → String → String → Prop
  | presentation, x, y => x = y
  | serialization, x, y => events x = events y
  | representation, x, y => graph x = graph y

def a0 := "a: x\nb: y\n"
def b0 := "# note\na: x\nb: y\n"
def c0 := "b: y\na: x\n"

theorem concrete {I : Type} (assign : View → I) (test : I → String → String → Prop)
    (ok : Exact obs assign test) : ∀ i j, assign i = assign j → i = j := by
  apply minimum obs assign test ok a0 b0 c0
  all_goals unfold obs <;> native_decide

example : graph a0 = some [("a","x"), ("b","y")] ∧ (events a0).isSome = true ∧
    (events c0).isSome = true := by native_decide

#print axioms minimum
#print axioms sufficient
#print axioms shared
#print axioms concrete

def main (args : List String) : IO Unit := do
  for path in args do
    let src ← IO.FS.readFile path
    IO.println ("ROW " ++ (Lean.toJson (events src,graph src)).compress)

namespace Access

-- The quotient abstracts away hidden data without assuming a canonical representative.
def same {X A : Type} (view : X → A) (x y : X) := view x = view y

theorem factors {X A B : Type} (view : X → A) (op : X → B) :
    (∃ f : Quot (same view) → B, ∀ x, f (Quot.mk _ x) = op x) ↔
      ∀ x y, view x = view y → op x = op y := by
  constructor
  · rintro ⟨f,h⟩ x y e
    exact (h x).symm.trans ((congrArg f (Quot.sound e)).trans (h y))
  · intro h
    exact ⟨Quot.lift op h, fun _ => rfl⟩

-- For any permitted sequence of unary edits, equality remains a congruence
-- exactly when it is preserved by every generator.
def execute {X U : Type} (step : U → X → X) (x : X) : List U → X
  | [] => x
  | u :: us => execute step (step u x) us

theorem edits {X U A : Type} (view : X → A) (step : U → X → X) :
    (∀ u x y, view x = view y → view (step u x) = view (step u y)) ↔
    ∀ us x y, view x = view y → view (execute step x us) = view (execute step y us) := by
  constructor
  · intro h us
    induction us with
    | nil => exact fun _ _ e => e
    | cons u us ih => exact fun x y e => ih _ _ (h u x y e)
  · exact fun h u x y e => h [u] x y e

def hasNote (s : String) := s.startsWith "#"
def firstKey (s : String) : Option String := do
  let .ok (.mapping _ pairs _ _) := parseYamlSingle s | none
  for (k,_) in pairs do
    if let .scalar v := k then return v.content
  none

theorem commentsHidden :
    ¬ ∃ f : Quot (same events) → Bool, ∀ x, f (Quot.mk _ x) = hasNote x := by
  intro h
  have bad := (factors events hasNote).mp h a0 b0 (by native_decide)
  exact (show hasNote a0 ≠ hasNote b0 by native_decide) bad

theorem orderHidden :
    ¬ ∃ f : Quot (same graph) → Option String, ∀ x, f (Quot.mk _ x) = firstKey x := by
  intro h
  have bad := (factors graph firstKey).mp h a0 c0 (by native_decide)
  exact (show firstKey a0 ≠ firstKey c0 by native_decide) bad

#print axioms factors
#print axioms edits
#print axioms commentsHidden
#print axioms orderHidden
end Access
