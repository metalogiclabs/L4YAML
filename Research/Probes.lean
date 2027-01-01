import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TokenEvents

open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
namespace Probe
abbrev Docs := Array YamlDocument
abbrev Result := Except ScanError Docs
def events (x : String) : Option (List Event) :=
  match scanFiltered x with
  | .error _ => none
  | .ok ts => some (tokenEvents ts)

def roots (r : Result) : Option (List YamlValue) :=
  match r with
  | .error _ => none
  | .ok ds => some (ds.toList.map YamlDocument.value)

def collision (x y : String) : Bool :=
  (events x).isSome && events x == events y &&
  (roots (parseYaml x)).isSome && (roots (parseYaml y)).isSome &&
  roots (parseYaml x) != roots (parseYaml y)

def pairs := [
  ("a","b"), ("[]","{}"), ("[a,b]","[b,a]"),
  ("[[a],b]","[a,[b]]"), ("{a: b}","{b: a}"),
  ("!red a","!blue a"), ("[&a x,*a]","[&a y,*a]"),
  ("a","'a'"), ("--- a\n--- b","--- b\n--- a")]

#eval pairs.map fun (x,y) => (x,y,events x,events y,collision x y)
#guard pairs.all fun (x,y) => collision x y

/-- Mutate within the successful stream reader, before composition.
Only select, reorder or repeat existing documents. -/
def alter (f : Docs → Docs) (ds : Docs) : Docs :=
  if ds.size ≤ 1 then ds else f ds

def changed (f : Docs → Docs) (r : Result) : Result :=
  match r with
  | .error e => .error e
  | .ok ds => .ok ((alter f ds).map YamlDocument.compose)

theorem success (f : Docs → Docs) (x : String) :
    (∃ ds, changed f (parseYamlRaw x) = .ok ds) ↔ (∃ ds, parseYaml x = .ok ds) := by
  cases h : parseYamlRaw x <;> simp [parseYaml, h, changed]

theorem singleton (f : Docs → Docs) (x : String) (ds : Docs)
    (h : parseYaml x = .ok ds) (hs : ds.size = 1) :
    changed f (parseYamlRaw x) = .ok ds := by
  cases hr : parseYamlRaw x with
  | error e => simp [parseYaml, hr] at h
  | ok raw =>
    simp [parseYaml, hr] at h
    subst ds
    simp only [Array.size_map] at hs
    simp [changed, alter, hs]

/-- The six nonidentity selections of length 0, 1 or 2 from
two documents, plus duplication of the whole stream in place of
the identity. No comparison or equality on documents is required. -/
inductive Edit where
  | erase | first | second | swap | twice | repeatFirst | repeatSecond

def select (e : Edit) (ds : Docs) : Docs :=
  match ds.toList with
  | [a,b] =>
    match e with
    | .erase => #[]
    | .first => #[a]
    | .second => #[b]
    | .swap => #[b,a]
    | .twice => #[a,b,a,b]
    | .repeatFirst => #[a,a]
    | .repeatSecond => #[b,b]
  | _ => ds

def edits : List (Docs → Docs) :=
  [select .erase, select .first, select .second, select .swap,
   select .twice, select .repeatFirst, select .repeatSecond]

/-- Transfers every per-document postcondition, before or after
composition, including predicates depending on the original input. -/
theorem per_document (e : Edit) (ds : Docs) (P : YamlDocument → Prop)
    (h : ∀ d ∈ ds.toList, P d) :
    ∀ d ∈ (alter (select e) ds).toList, P d := by
  unfold alter
  split
  · exact h
  · unfold select
    split
    · rename_i a b hab
      rw [hab] at h
      simp at h
      cases e <;> simp [h.1, h.2]
    · exact h
#print axioms per_document

def sample := "--- a\n--- b"
def expected := some [YamlValue.plainScalar "a", YamlValue.plainScalar "b"]
#guard roots (parseYaml sample) == expected
#guard edits.all fun f => roots (changed f (parseYamlRaw sample)) != expected

/-- Every adequate trace on complete accepted inputs must separate
any two distinct outputs. Relative to a retained validation trace,
pairing with semantic output is the coarsest sufficient refinement. -/
theorem minimum {X V D T : Type} (v : X → V) (d : X → D) (t : X → T)
    (keep : ∀ x y, t x = t y → v x = v y)
    (decode : T → D) (law : ∀ x, decode (t x) = d x) :
    ∀ x y, t x = t y → (v x, d x) = (v y, d y) := by
  intro x y h
  exact Prod.ext (keep x y h) ((law x).symm.trans ((congrArg decode h).trans (law y)))

/-- The August all-futures bound for prefixes. -/
theorem prefix_bound {T D : Type} (code : String → T) (obs : String → D)
    (step : ∀ x y, code x = code y → ∀ z, code (x ++ z) = code (y ++ z))
    (adequate : ∀ x y, code x = code y → obs x = obs y)
    (x y : String) (h : code x = code y) :
    ∀ z, obs (x ++ z) = obs (y ++ z) :=
  fun z => adequate _ _ (step x y h z)

#print axioms success
#print axioms singleton
#print axioms minimum
#print axioms prefix_bound

/-- A single content requirement, independent of the parser, for the
two-document fixture. The test of each edit here uses native evaluation.
The universal rejection step below uses only list membership. -/
def agrees (r : Result) : Bool := roots r == expected

theorem all_rejected
    (checked : edits.all (fun f => !(agrees (changed f (parseYamlRaw sample)))) = true)
    (f : Docs → Docs) (hf : f ∈ edits) :
    ¬ agrees (changed f (parseYamlRaw sample)) = true := by
  have h := List.all_eq_true.mp checked f hf
  simpa using h

/-- The two literal documents are specified by hand. This regression
certificate is intentionally outside the upstream library axiom budget. -/
theorem fixture : agrees (parseYaml sample) = true ∧
    ∀ f ∈ edits, ¬ agrees (changed f (parseYamlRaw sample)) = true := by
  have checked : agrees (parseYaml sample) = true ∧
      edits.all (fun f => !(agrees (changed f (parseYamlRaw sample)))) = true := by
    native_decide
  exact ⟨checked.1, all_rejected checked.2⟩
#print axioms fixture

/-- Exact output is fixed if only the public wrapper is mutated. -/
theorem fixed_by_pipeline (p : String → Result)
    (pipe : ∀ x ts ds, scanFiltered x = .ok ts → parseStream ts = .ok ds →
      p x = .ok (ds.map YamlDocument.compose))
    (x : String) (ds : Docs) (h : parseYaml x = .ok ds) : p x = .ok ds := by
  cases hs : scanFiltered x with
  | error e => simp [parseYaml, parseYamlRaw, hs] at h
  | ok ts =>
    cases ht : parseStream ts with
    | error e => simp [parseYaml, parseYamlRaw, hs, ht] at h
    | ok raw =>
      simp [parseYaml, parseYamlRaw, hs, ht] at h
      subst ds
      exact pipe x ts raw hs ht

/-- For unrestricted string continuation, the residual function is
itself a sufficient incremental interface. -/
def residual {D : Type} (obs : String → D) (x : String) : String → D :=
  fun z => obs (x ++ z)

theorem residual_read {D : Type} (obs : String → D) (x : String) :
    residual obs x "" = obs x := by simp [residual]

theorem residual_step {D : Type} (obs : String → D) (x y : String)
    (h : residual obs x = residual obs y) (z : String) :
    residual obs (x ++ z) = residual obs (y ++ z) := by
  funext w
  simpa [residual, String.append_assoc] using congrFun h (z ++ w)

theorem coarsest {T D : Type} (code : String → T) (obs : String → D)
    (step : ∀ x y, code x = code y → ∀ z, code (x ++ z) = code (y ++ z))
    (adequate : ∀ x y, code x = code y → obs x = obs y)
    (x y : String) (h : code x = code y) : residual obs x = residual obs y :=
  funext (prefix_bound code obs step adequate x y h)

#print axioms all_rejected
#print axioms fixed_by_pipeline
#print axioms coarsest

/-- Seven edits and the unmodified parser. Project only the ordered strings
of a scalar-only output on the selected test. -/
def trial (i : Fin 8) (x : String) : Result :=
  match i.val with
  | 0 => parseYaml x
  | 1 => changed (select .erase) (parseYamlRaw x)
  | 2 => changed (select .first) (parseYamlRaw x)
  | 3 => changed (select .second) (parseYamlRaw x)
  | 4 => changed (select .swap) (parseYamlRaw x)
  | 5 => changed (select .twice) (parseYamlRaw x)
  | 6 => changed (select .repeatFirst) (parseYamlRaw x)
  | _ => changed (select .repeatSecond) (parseYamlRaw x)

def view (r : Result) : Option (List String) :=
  (roots r).bind fun vs => vs.mapM fun
    | .scalar s => some s.content
    | _ => none

#eval (List.finRange 8).map fun i => view (trial i sample)

theorem identify : ∀ i j : Fin 8, view (trial i sample) = view (trial j sample) → i = j := by
  native_decide

/-- An exact test basis relative to this finite population, even though
the comparison on the right ranges over all strings and full results. -/
theorem terminal (i j : Fin 8) :
    view (trial i sample) = view (trial j sample) ↔ ∀ x, trial i x = trial j x := by
  constructor
  · intro h
    rw [identify i j h]
    exact fun _ => rfl
  · intro h
    rw [h sample]

theorem empty_not_exact :
    ¬ ∀ i j : Fin 8, (∀ x ∈ ([] : List String), view (trial i x) = view (trial j x)) →
      ∀ x, trial i x = trial j x := by
  intro h
  have e := (terminal 0 1).mpr (h 0 1 (by simp))
  exact (by decide : (0 : Fin 8) ≠ 1) (identify _ _ e)

def accepts (x : String) := (parseYaml x).isOk
#eval (["a","[]","a]","[]]","--- a","a: b","a: b: c"]).map fun x =>
  (x, events x, accepts x)

theorem extra_terminal_information :
    accepts "a" = true ∧ accepts "--- a" = true ∧ events "a" ≠ events "--- a" := by
  native_decide

theorem not_prefix_sufficient :
    ¬ ∀ x y, events x = events y → ∀ z, accepts (x ++ z) = accepts (y ++ z) := by
  have h : events "a" = events "[]" ∧ accepts ("a" ++ "]") ≠ accepts ("[]" ++ "]") := by
    native_decide
  intro good
  exact h.2 (good _ _ h.1 "]")

#print axioms terminal
#print axioms empty_not_exact
#print axioms extra_terminal_information
#print axioms not_prefix_sufficient

end Probe
