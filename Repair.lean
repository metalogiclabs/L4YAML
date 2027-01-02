import L4YAML.Parser.Composition
/- Copyright (c) 2026. Released under Apache 2.0. The experimental walker
adapts L4YAML/Spec/Types.lean at f11dacc0. No library changes. -/
namespace L4YAML
namespace Reserve
abbrev H := List (String × YamlValue)
def enter (name : Option String) (h : H) : H :=
  match name with
  | none => h
  | some a => (a,.alias a) :: h

def finish (old current : H) (a : String) (v : YamlValue) : H :=
  current.take (current.length - (old.length + 1)) ++ ((a,v) :: old)

/-- Finishing a collection preserves every newer declaration. -/
lemma order (old newer : H) (a : String) (v : YamlValue) :
    finish old (newer ++ enter (some a) old) a v = newer ++ ((a,v) :: old) := by
  simp [finish, enter]

def lookup (xs : H) (a : String) :=
  xs.findSome? (fun (n,v) => if n == a then some v else none)
lemma hide (xs : H) (a : String) : lookup (enter (some a) xs) a = some (.alias a) := by
  simp [lookup,enter]
lemma latest (xs ys : H) (a : String) (v w : YamlValue) :
    lookup (finish xs (((a,w)::ys) ++ enter (some a) xs) a v) a = some w := by
  rw [order]
  simp [lookup]

/-- Equality of all lookups is the coarsest stable observation for
arbitrary further declarations followed by a reference. -/
lemma terminal (xs ys : H) :
    (∀ zs : H, ∀ a, lookup (zs ++ xs) a = lookup (zs ++ ys) a) ↔
    (∀ a, lookup xs a = lookup ys a) := by
  constructor
  · exact fun h => h []
  · intro h zs a
    induction zs with
    | nil => exact h a
    | cons b bs ih =>
      obtain ⟨n,v⟩ := b
      by_cases e : n = a <;> simp [lookup,List.findSome?,e] at ih ⊢ <;> exact ih
end Reserve

def YamlValue.orderedCandidate (v : YamlValue) (anchors : Array (String × YamlValue))
    (env : List (String × YamlValue) := []) : YamlValue × List (String × YamlValue) :=
  match v with
  | .scalar s =>
    (v, match s.anchor with
        | some a => (a, YamlValue.scalar { s with anchor := none } |>.adaptForFlowContext) :: env
        | none => env)
  | .sequence style items tag anchor =>
    let r := goList anchors items.toList (Reserve.enter anchor env)
    let v' := YamlValue.sequence style r.fst.toArray tag anchor
    (v', match anchor with
         | some a => Reserve.finish env r.snd a v'.stripAnchors.adaptForFlowContext
         | none => r.snd)
  | .mapping style pairs tag anchor =>
    let r := goPairs anchors pairs.toList (Reserve.enter anchor env)
    let v' := YamlValue.mapping style r.fst.toArray tag anchor
    (v', match anchor with
         | some a => Reserve.finish env r.snd a v'.stripAnchors.adaptForFlowContext
         | none => r.snd)
  | .alias name =>
    match env.findSome? (fun (n, val) => if n == name then some val else none) with
    | some val => (val, env)
    | none => (v, env)  -- unresolved alias: preserve as-is
where
  /-- Resolve a list of values in order, threading the binding environment. -/
  goList (anchors : Array (String × YamlValue)) :
      List YamlValue → List (String × YamlValue)
      → List YamlValue × List (String × YamlValue)
    | [], env => ([], env)
    | v :: vs, env =>
      let r := v.orderedCandidate anchors env
      let rs := goList anchors vs r.snd
      (r.fst :: rs.fst, rs.snd)
  /-- Resolve a list of key-value pairs in order (key before value),
      threading the binding environment. -/
  goPairs (anchors : Array (String × YamlValue)) :
      List (YamlValue × YamlValue) → List (String × YamlValue)
      → List (YamlValue × YamlValue) × List (String × YamlValue)
    | [], env => ([], env)
    | (k, v) :: rest, env =>
      let rk := k.orderedCandidate anchors env
      let rv := v.orderedCandidate anchors rk.snd
      let rs := goPairs anchors rest rv.snd
      ((rk.fst, rv.fst) :: rs.fst, rs.snd)


def fixed (x : String) : Except ScanError (Array YamlDocument) :=
  match TokenParser.parseYamlRaw x with
  | .error e => .error e
  | .ok ds => .ok (ds.map fun d =>
      {d with anchors := #[], value := (d.value.orderedCandidate #[] []).1.stripAnchors })
end L4YAML
open L4YAML L4YAML.TokenParser
namespace EntryOrder
inductive Kind where | atom | seq | obj | ref
  deriving DecidableEq, Repr
def kind : YamlValue → Kind
  | .scalar _ => .atom
  | .sequence .. => .seq
  | .mapping .. => .obj
  | .alias _ => .ref
abbrev Reader := String → Except ScanError (Array YamlDocument)
def last (p : Reader) (x : String) : Option Kind := do
  let ds ← (p x).toOption
  let d ← ds[0]?
  match d.value with
  | .sequence _ xs _ _ => return kind (← xs[1]?)
  | _ => none

/-- Generate syntax by address. The closest declaration has priority.
Three name layouts exhaust the cases that bind the final reference. -/
def names (n : Fin 3) :=
  if n.val = 0 then ("a","a") else if n.val = 1 then ("b","a") else ("a","b")
def term (k : Fin 3) :=
  if k.val = 0 then ("x", Kind.atom) else if k.val = 1 then ("[x]",Kind.seq) else ("{k: x}",Kind.obj)
def text (m : Bool) (n k : Fin 3) :=
  let child := "&" ++ (names n).2 ++ " " ++ (term k).1
  let body := if m then "{v: " ++ child ++ "}" else "[" ++ child ++ "]"
  "[&" ++ (names n).1 ++ " " ++ body ++ ", *a]"
def expect (m : Bool) (n k : Fin 3) :=
  if (names n).2 = "a" then (term k).2 else if m then Kind.obj else Kind.seq
def Law (p : Reader) := ∀ m n k, last p (text m n k) = some (expect m n k)
lemma accepted : ∀ m n k, (parseYaml (text m n k)).isOk = true := by native_decide
lemma old : ∀ m n k, last parseYaml (text m n k) =
    some (if (names n).1 = "a" then (if m then Kind.obj else Kind.seq) else (term k).2) := by
  native_decide
lemma refuted : ¬ Law parseYaml := by
  intro h
  have hj : last parseYaml (text false 0 0) = some Kind.atom := h false 0 0
  have hk : last parseYaml (text false 0 0) = some Kind.seq := old false 0 0
  exact (by decide : Kind.atom ≠ Kind.seq) (Option.some.inj (hj.symm.trans hk))
lemma candidate : Law fixed := by unfold Law; native_decide
#print axioms refuted
#print axioms candidate
#print axioms Reserve.order
#print axioms Reserve.latest
#print axioms Reserve.terminal

def scalar (s : String) : YamlValue := .scalar {content := s, style := .plain}
def seq (x : YamlValue) : YamlValue := .sequence .flow #[x] none none
def obj (x : YamlValue) : YamlValue := .mapping .flow #[(scalar "k",x)] none none
def expected (m : Bool) (n k : Fin 3) : Array YamlDocument :=
  let x := scalar "x"
  let child := if k.val = 0 then x else if k.val = 1 then seq x else obj x
  let outer := if m then .mapping .flow #[(scalar "v",child)] none none else seq child
  let target := if (names n).2 = "a" then child else outer
  #[{value := .sequence .flow #[outer,target] none none}]

def agrees (p : Reader) (m : Bool) (n k : Fin 3) :=
  (p (text m n k)).toOption == some (expected m n k)
lemma full_candidate : ∀ m n k, agrees fixed m n k = true := by native_decide
lemma full_old : ∀ m n k, agrees parseYaml m n k = decide (n.val ≠ 0) := by native_decide
#print axioms full_candidate
#print axioms full_old

/-- Querying a reference inside its own collection after a previous
same-name declaration must not silently return the earlier scalar. -/
def inner (p : Reader) : Option Kind := do
  let ds ← (p "[&a x, &a [*a]]").toOption
  let d ← ds[0]?
  match d.value with
  | .sequence _ xs _ _ =>
    match ← xs[1]? with
    | .sequence _ ys _ _ => return kind (← ys[0]?)
    | _ => none
  | _ => none
lemma cycle_control : inner parseYaml = some .atom ∧ inner fixed = some .ref := by native_decide
end EntryOrder
