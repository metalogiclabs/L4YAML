import L4YAML.Proofs.Completeness
import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TokenEvents

open L4YAML L4YAML.TokenParser
namespace LinkRepair

/-- Paths are document-local. Mapping keys and values have independent
positions even if their scalar keys are equal or not scalar at all. -/
inductive Slot where
  | item (index : Nat)
  | key (index : Nat)
  | value (index : Nat)
  deriving Repr, DecidableEq
abbrev Path := List Slot
inductive Site where
  | bind (a : String) (atPath : Path)
  | use (a : String) (atPath : Path)
  deriving Repr, DecidableEq
abbrev Edge := Path × Option Path
abbrev Env := String → Option Path

def mark (p : Path) : Option String → List Site
  | none => []
  | some a => [.bind a p]

/-- Bind collection names on entry. Child slots are in serialization order. -/
def sites (v : YamlValue) (p : Path) : List Site :=
  match v with
  | .scalar s => mark p s.anchor
  | .alias a => [.use a p]
  | .sequence _ xs _ a => mark p a ++ items xs.toList p 0
  | .mapping _ xs _ a => mark p a ++ pairs xs.toList p 0
where
  items : List YamlValue → Path → Nat → List Site
    | [], _, _ => []
    | x::xs, p, n => sites x (p ++ [.item n]) ++ items xs p (n+1)
  pairs : List (YamlValue × YamlValue) → Path → Nat → List Site
    | [], _, _ => []
    | (k,v)::xs, p, n =>
      sites k (p ++ [.key n]) ++ sites v (p ++ [.value n]) ++ pairs xs p (n+1)

def emptyEnv : Env := fun _ => none
def put (e : Env) (a : String) (p : Path) : Env :=
  fun b => if b = a then some p else e b

def route (e : Env) : List Site → List Edge
  | [] => []
  | .bind a p :: xs => route (put e a p) xs
  | .use a p :: xs => (p,e a) :: route e xs

/-- Independent specification. Search backwards through the full history,
including previous uses, stopping at the nearest matching definition. -/
def lookup (a : String) : List Site → Option Path
  | [] => none
  | .bind b p :: xs => if a = b then some p else lookup a xs
  | .use _ _ :: xs => lookup a xs

def reference (history : List Site) : List Site → List Edge
  | [] => []
  | .bind a p :: xs => reference (.bind a p :: history) xs
  | .use a p :: xs => (p,lookup a history) :: reference (.use a p :: history) xs

theorem route_correct (xs : List Site) (e : Env) (history : List Site)
    (h : ∀ a, e a = lookup a history) : route e xs = reference history xs := by
  induction xs generalizing e history with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | bind a p =>
      apply ih (put e a p) (.bind a p :: history)
      intro b
      simp [put,lookup,h]
    | use a p =>
      rw [route,reference,h a]
      exact congrArg (List.cons _) (ih e (.use a p :: history) h)

/-- August exactness. One alias query per possible name suffices.
The action domain is unrestricted site suffixes, including free uses. -/
theorem terminal (e f : Env) : (∀ xs, route e xs = route f xs) ↔ e = f := by
  constructor
  · intro h
    funext a
    simpa [route] using h [.use a []]
  · rintro rfl xs
    rfl

theorem least_state {T : Type} (code : Env → T) (run : T → List Site → List Edge)
    (correct : ∀ e xs, run (code e) xs = route e xs) (e f : Env)
    (h : code e = code f) : e = f :=
  (terminal e f).mp fun xs => by rw [← correct,← correct,h]

def links (d : YamlDocument) : List Edge := route emptyEnv (sites d.value [])
def specLinks (d : YamlDocument) : List Edge := reference [] (sites d.value [])

theorem links_correct (d : YamlDocument) : links d = specLinks d :=
  route_correct _ _ _ (fun _ => rfl)

abbrev Docs := Array YamlDocument
abbrev Result := Docs × List (List Edge)

/-- Keep the compatibility tree and expose edges separately. At an edge
source the edge overrides that entire subtree. No graph unfolding is needed. -/
def repair (ds : Docs) : Result := (ds.map YamlDocument.compose, ds.toList.map links)
def graphParse (input : String) : Except ScanError Result :=
  match parseYamlRaw input with
  | .error e => .error e
  | .ok ds => .ok (repair ds)

theorem projection (x : String) :
    (match graphParse x with
      | .error e => Except.error e
      | .ok v => Except.ok v.1) = parseYaml x := by
  cases h : parseYamlRaw x <;> simp [graphParse,parseYaml,repair,h]

theorem exact_output (a b : Docs) :
    repair a = repair b ↔ a.map YamlDocument.compose = b.map YamlDocument.compose ∧
      a.toList.map specLinks = b.toList.map specLinks := by
  have eq : links = specLinks := funext links_correct
  simp [repair,eq]

theorem least_output {T : Type} (code : Docs → T) (trees : T → Docs)
    (edges : T → List (List Edge))
    (ht : ∀ a, trees (code a) = a.map YamlDocument.compose)
    (he : ∀ a, edges (code a) = a.toList.map specLinks)
    (a b : Docs) (h : code a = code b) : repair a = repair b := by
  apply (exact_output a b).mpr
  constructor
  · rw [← ht,← ht,h]
  · rw [← he,← he,h]

def get (x : String) : Option Result :=
  match graphParse x with
  | .ok r => some r
  | .error _ => none

def events (x : String) := match Scanner.scanFiltered x with
  | .error _ => none
  | .ok ts => some (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents ts)

set_option synthInstance.maxSize 4096

def A := "[&a x, x, *a]"
def B := "[x, &a x, *a]"
def C := "[&a x, *a, x]"

#eval [A,B,C,"[&a x, &a [*a]]","[&a x, &b [*a]]","&a [*a]","{a: &q x, b: *q}"].map
  fun x => (x,(get x).map Prod.snd)

/-- Identical full trees and identical validation events still lose BOTH
which node was bound and which node was an alias. -/
theorem necessary :
    (get A).map Prod.fst = (get B).map Prod.fst ∧
    (get A).map Prod.fst = (get C).map Prod.fst ∧
    events A = events B ∧ events A = events C ∧
    (get A).map Prod.snd = some [[([.item 2],some [.item 0])]] ∧
    (get B).map Prod.snd = some [[([.item 2],some [.item 1])]] ∧
    (get C).map Prod.snd = some [[([.item 1],some [.item 0])]] := by
  repeat' apply And.intro
  all_goals native_decide

theorem repaired :
    (get "[&a x, &a [*a]]").map Prod.snd = some [[([.item 1,.item 0],some [.item 1])]] ∧
    (get "[&a x, &b [*a]]").map Prod.snd = some [[([.item 1,.item 0],some [.item 0])]] ∧
    (get "&a [*a]").map Prod.snd = some [[([.item 0],some [])]] ∧
    (get "{a: &q x, b: *q}").map Prod.snd = some [[([.value 1],some [.value 0])]] := by
  repeat' apply And.intro
  all_goals native_decide

#print axioms route_correct
#print axioms terminal
#print axioms least_state
#print axioms links_correct
#print axioms projection
#print axioms exact_output
#print axioms least_output
#print axioms necessary
#print axioms repaired
/-- The validation trace plus every public document field still
cannot recover the reference edges. -/
def oldView (x : String) := (events x, (get x).map Prod.fst)
def observed (x : String) := (get x).map Prod.snd
theorem no_old_decoder : ¬ ∃ decode : (Option (List L4YAML.Proofs.Serialization.SerializationWellFormed.Event) × Option Docs) → Option (List (List Edge)),
    ∀ x, decode (oldView x) = observed x := by
  rintro ⟨decode,h⟩
  obtain ⟨ab,_,ev,_,ha,hb,_⟩ := necessary
  have eq : oldView A = oldView B := Prod.ext ev ab
  have bad := (h A).symm.trans ((congrArg decode eq).trans (h B))
  unfold observed at bad
  rw [ha,hb] at bad
  contradiction

/-- No repeated unfolding. A cyclic graph supports every finite walk.
A missing link means an ordinary child. An unresolved link fails. This
computes addresses only, leaving bounds checks to the tree reader. -/
def follow (es : List Edge) (p : Path) : Option Path :=
  match es.find? (fun edge => edge.1 == p) with
  | none => some p
  | some edge => edge.2

def walk (es : List Edge) (p : Path) : Path → Option Path
  | [] => some p
  | i::is => (follow es (p ++ [i])).bind fun q => walk es q is

theorem cycles (n : Nat) :
    walk [([.item 1,.item 0],some [.item 1])] [.item 1] (List.replicate n (.item 0)) =
      some [.item 1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,walk]
    exact ih

/-- Three independent faults invisible to every test observing the tree alone. -/
inductive Fault where | erase | moveUse | redirect
def corrupt (f : Fault) (e : List Edge) : List Edge :=
  match f with
  | .erase => []
  | .moveUse => e.map fun edge => ([],edge.2)
  | .redirect => e.map fun edge => (edge.1,some [])

def damage (f : Fault) (r : Result) : Result := (r.1,r.2.map (corrupt f))
theorem invisible (f : Fault) (r : Result) : (damage f r).1 = r.1 := rfl

theorem rejected (f : Fault) :
    ((get A).map (damage f)).map Prod.snd ≠ some [[([.item 2],some [.item 0])]] := by
  have eq := necessary.2.2.2.2.1
  have mapEq : ((get A).map (damage f)).map Prod.snd =
      ((get A).map Prod.snd).map (List.map (corrupt f)) := by
    cases get A <;> rfl
  rw [mapEq,eq]
  cases f <;> decide

#print axioms no_old_decoder
#print axioms cycles
#print axioms invisible
#print axioms rejected

end LinkRepair
