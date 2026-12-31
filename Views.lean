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
