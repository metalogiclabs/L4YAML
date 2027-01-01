import Binding
import LinkRepair

/- Per-document bridge from declaration numbers to graph edges.
   The source of locations is a separate obligation from name resolution. -/
namespace AddressBridge
open LinkRepair Binding L4YAML.Proofs.Serialization.SerializationWellFormed

def event : Site → Event
  | .bind a _ => .defineAnchor a
  | .use a _ => .useAlias a

def definitions : List Site → List Path
  | [] => []
  | .bind _ p :: xs => p :: definitions xs
  | .use _ _ :: xs => definitions xs

def uses : List Site → List Path
  | [] => []
  | .bind _ _ :: xs => uses xs
  | .use _ p :: xs => p :: uses xs

def locate (all : List Path) (n : Nat) := (all.drop n).head?

def decode (all src : List Path) (ids : List (Option Nat)) : List Edge :=
  src.zip (ids.map (fun id => id.bind (locate all)))

theorem simulate (xs : List Site) (all : List Path) (s : Binding.State) (e : LinkRepair.Env)
    (cursor : all.drop s.next = definitions xs)
    (agree : ∀ a, e a = (s.last a).bind (locate all)) :
    route e xs = decode all (uses xs) (answers s (xs.map event)) := by
  induction xs generalizing s e with
  | nil => simp [route,uses,decode]
  | cons x xs ih =>
    cases x with
    | bind a p =>
      simp only [definitions] at cursor
      have tail : all.drop (s.next + 1) = definitions xs := by
        rw [← List.drop_drop, cursor]
        rfl
      have head : locate all s.next = some p := by simp [locate,cursor]
      simp only [route,List.map_cons,event,answers,uses]
      apply ih
      · exact tail
      · intro b
        by_cases h : b = a
        · subst b
          simpa [put,step] using head.symm
        · simpa [put,step,h] using agree b
    | use a p =>
      have recEq := ih s e cursor agree
      rw [route,recEq,agree a]
      simp [uses,event,answers,decode]

theorem reconstruct (xs : List Site) :
    reference [] xs =
      decode (definitions xs) (uses xs) (answers fresh (xs.map event)) := by
  rw [← route_correct xs emptyEnv [] (fun _ => rfl)]
  exact simulate xs (definitions xs) fresh emptyEnv (by simp [fresh]) (fun _ => rfl)

theorem doc (d : L4YAML.YamlDocument) :
    links d = decode (definitions (sites d.value [])) (uses (sites d.value []))
      (answers fresh ((sites d.value []).map event)) := by
  rw [links_correct]
  exact reconstruct _

/-- Erase *all* unused declaration positions. Two layouts give the
same ordered edges exactly when the observed sources and the selected
target positions agree. No assumptions about equality of node values. -/
theorem exact_edges (xs ys : List Site) :
    reference [] xs = reference [] ys ↔
      (reference [] xs).map Prod.fst = (reference [] ys).map Prod.fst ∧
      (reference [] xs).map Prod.snd = (reference [] ys).map Prod.snd := by
  constructor
  · intro h
    exact ⟨congrArg _ h, congrArg _ h⟩
  · rintro ⟨hs,ht⟩
    have pair : ∀ z : List Edge, List.zip (z.map Prod.fst) (z.map Prod.snd) = z := by
      intro z
      induction z with
      | nil => rfl
      | cons a z ih =>
        change (a.1,a.2) :: List.zip (z.map Prod.fst) (z.map Prod.snd) = a :: z
        rw [ih]
    calc
      _ = List.zip ((reference [] xs).map Prod.fst) ((reference [] xs).map Prod.snd) := (pair _).symm
      _ = _ := by rw [hs,ht,pair]

#print axioms simulate
#print axioms reconstruct
#print axioms doc
#print axioms exact_edges
end AddressBridge
