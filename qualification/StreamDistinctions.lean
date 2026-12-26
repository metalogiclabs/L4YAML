import L4YAML.Scanner.Scanner
open L4YAML L4YAML.Scanner

/- The search for examples lives in StreamTrial. These checks use only the scanner. -/
namespace StreamDistinctions

def seed (i : String) :=
  let s := (ScannerState.mk' i).emit .streamStart
  match s.peek? with
  | some '\uFEFF' => s.consumeBOM
  | _ => s

/-- Seek a byte offset using only successful native transitions. -/
def seek (pos : Nat) (s : ScannerState) : Nat → Option ScannerState
  | 0 => none
  | n+1 => if s.offset=pos then some s else
    match scanNextToken s with
    | .ok (some t) => seek pos t n
    | _ => none

def result (i : String) : Option Nat :=
  match scan i with
  | .ok _ => none
  | .error e => some e.ctorIdx

def viewAt (i : String) (pos level : Nat) := do
  let s ← seek pos (seed i) (pos+1)
  return (String.Pos.Raw.extract s.input ⟨s.offset⟩ s.input.rawEndPos,
    if level ≥ 1 then s.flowLevel else 0, if level ≥ 2 then s.col else 0,
    if level ≥ 3 then s.currentIndent else 0, if level ≥ 4 then s.line else 0,
    level ≥ 5 && s.simpleKeyAllowed)

def Witness (k level : Nat) (x y : String) (a b : Nat) : Prop :=
  (viewAt x a level).isSome=true ∧ viewAt x a level=viewAt y b level ∧
  result x=none ∧ result y=some k

instance (k level x y a b) : Decidable (Witness k level x y a b) := by
  unfold Witness; infer_instance

def Loses (k level : Nat) := ∃ x y a b, Witness k level x y a b

theorem insufficient {k level : Nat} (h : Loses k level) :
    ¬∃ f : String × Nat × Nat × Int × Nat × Bool → Bool,
      ∀ i a v, viewAt i a level=some v → (f v=true ↔ result i=some k) := by
  obtain ⟨x,y,a,b,hv,he,hx,hy⟩ := h
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hv
  rintro ⟨f,h⟩
  have hh := (h x a v hv).mp ((h y b v (he.symm.trans hv)).mpr hy)
  rw [hx] at hh
  contradiction

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem lost0 : Loses 0 5 := by refine ⟨"? k\t:", "-\tx\t:", 4, 4, ?_⟩; decide +kernel
#print axioms lost0
theorem lost19 : Loses 19 5 := by refine ⟨"!t &a\na", "&a &a\na", 2, 2, ?_⟩; decide +kernel
#print axioms lost19
theorem lost22 : Loses 22 5 := by refine ⟨"?\n a", "-\n[]", 4, 4, ?_⟩; decide +kernel
#print axioms lost22
theorem lost25 : Loses 25 5 := by refine ⟨"- -", ": -", 1, 1, ?_⟩; decide +kernel
#print axioms lost25
theorem lost26 : Loses 26 5 := by refine ⟨"- :", ": :", 1, 1, ?_⟩; decide +kernel
#print axioms lost26
theorem lost30 : Loses 30 5 := by refine ⟨":\n:", "-\n:", 1, 1, ?_⟩; decide +kernel
#print axioms lost30
theorem lost36 : Loses 36 5 := by refine ⟨"?\n a", "-\nx}", 4, 4, ?_⟩; decide +kernel
#print axioms lost36
theorem lost42 : Loses 42 5 := by refine ⟨"-\n x: y", "? a\n x: y", 4, 6, ?_⟩; decide +kernel
#print axioms lost42
theorem lost41 : Loses 41 4 := by refine ⟨"&a :\n *a", "- !t\n *a", 4, 4, ?_⟩; decide +kernel
#print axioms lost41
theorem lost20 : Loses 20 2 := by refine ⟨"&a \"a\nb\"", "a: \"a\nb\"", 2, 2, ?_⟩; decide +kernel
#print axioms lost20
/-- Targeted one-character intervention beyond the bounded generator. -/
theorem anchorChange : Loses 41 5 := by
  refine ⟨"&a [*a]", "&b [*a]", 4, 4, ?_⟩
  decide +kernel
#print axioms anchorChange
#print axioms insufficient
end StreamDistinctions
