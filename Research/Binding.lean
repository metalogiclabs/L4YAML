import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TokenEvents

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
namespace Binding

/-- Addresses are declaration numbers, starting at zero within a document.
An alias can refer to the start of a collection before its end. -/
structure State where
  next : Nat
  last : String → Option Nat

def fresh : State := ⟨0, fun _ => none⟩

def step (s : State) : Event → State
  | .beginDocument | .endDocument => fresh
  | .defineAnchor a => ⟨s.next + 1, fun b => if b = a then some s.next else s.last b⟩
  | _ => s

def answers (s : State) : List Event → List (Option Nat)
  | [] => []
  | .useAlias a :: es => s.last a :: answers s es
  | e :: es => answers (step s e) es

def leaves (a : String) : Event → Prop
  | .beginDocument | .endDocument => False
  | .defineAnchor b => a ≠ b
  | _ => True

theorem unchanged (s : State) (a : String) (tail : List Event)
    (h : ∀ e ∈ tail, leaves a e) : (tail.foldl step s).last a = s.last a := by
  induction tail generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih _ (fun x hx => h x (by simp [hx]))]
    have he := h e (by simp)
    cases e <;> simp_all [leaves,step]

/-- Last preceding definition wins, including an unclosed collection. -/
theorem latest (pre tail : List Event) (a : String) (h : ∀ e ∈ tail, leaves a e) :
    ((pre ++ [Event.defineAnchor a] ++ tail).foldl step fresh).last a =
      some (pre.foldl step fresh).next := by
  rw [List.foldl_append, unchanged _ _ _ h, List.foldl_append]
  simp [step]

theorem append (s : State) (xs ys : List Event) :
    answers s (xs ++ ys) = answers s xs ++ answers (xs.foldl step s) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [answers,step,ih]

/-- August behavioural quotient for the declared observation: all future
alias targets, including unbound uses, over arbitrary event suffixes. -/
theorem exact (s t : State) :
    (∀ z, answers s z = answers t z) ↔ s = t := by
  constructor
  · intro h
    have hn := h [.defineAnchor "x",.useAlias "x"]
    simp [answers,step] at hn
    have hl : s.last = t.last := by
      funext a
      simpa [answers] using h [.useAlias a]
    cases s
    cases t
    simp_all
  · rintro rfl z
    rfl

theorem least {T : Type} (code : State → T) (run : T → List Event → List (Option Nat))
    (correct : ∀ s z, run (code s) z = answers s z) (s t : State) (h : code s = code t) :
    s = t := (exact s t).mp (fun z => by rw [← correct,← correct,h])

def project (x : String) : Option (List (Option Nat)) := do
  let .ok ts := scanFiltered x | none
  return answers fresh (tokenEvents ts)

theorem separated :
    project "[&a x, &a [*a]]" = some [some 1] ∧
    project "[&a x, &b [*a]]" = some [some 0] ∧
    project "&a [*a]" = some [some 0] := by native_decide

#print axioms latest
#print axioms append
#print axioms exact
#print axioms least
#print axioms separated
end Binding
