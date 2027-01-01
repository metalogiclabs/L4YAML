import L4YAML.Parser.Composition

open L4YAML
namespace DocumentTrace

/-- A flat, typed stack program. A collection starts empty. Children
are encoded last-to-first so that cons restores presentation order. -/
inductive Step where
  | leaf (s : Scalar)
  | alias (name : String)
  | seq (style : CollectionStyle) (tag anchor : Option String)
  | map (style : CollectionStyle) (tag anchor : Option String)
  | item
  | pair

abbrev Stack := List YamlValue
def exec : Option Stack → Step → Option Stack
  | some vs, .leaf s => some (.scalar s :: vs)
  | some vs, .alias n => some (.alias n :: vs)
  | some vs, .seq st t a => some (.sequence st #[] t a :: vs)
  | some vs, .map st t a => some (.mapping st #[] t a :: vs)
  | some (x :: .sequence st xs t a :: vs), .item =>
    some (.sequence st (x :: xs.toList).toArray t a :: vs)
  | some (v :: k :: .mapping st xs t a :: vs), .pair =>
    some (.mapping st ((k,v) :: xs.toList).toArray t a :: vs)
  | _, _ => none

def encode : YamlValue → List Step
  | .scalar s => [.leaf s]
  | .alias n => [.alias n]
  | .sequence st xs t a => .seq st t a :: items xs.toList
  | .mapping st xs t a => .map st t a :: pairs xs.toList
where
  items : List YamlValue → List Step
    | [] => []
    | x::xs => items xs ++ encode x ++ [.item]
  pairs : List (YamlValue × YamlValue) → List Step
    | [] => []
    | (k,v)::xs => pairs xs ++ encode k ++ encode v ++ [.pair]

theorem replay (v : YamlValue) (s : Stack) :
    (encode v).foldl exec (some s) = some (v::s) := by
  cases v with
  | scalar x => simp [encode,exec]
  | alias n => simp [encode,exec]
  | sequence st xs t a =>
    cases xs with
    | mk xs => simpa [encode,exec] using listOK xs st t a s
  | mapping st xs t a =>
    cases xs with
    | mk xs => simpa [encode,exec] using mapOK xs st t a s
where
  listOK (xs : List YamlValue) (st : CollectionStyle) (t a : Option String) (s : Stack) :
      (encode.items xs).foldl exec (some (.sequence st #[] t a :: s)) =
        some (.sequence st xs.toArray t a :: s) := by
    cases xs with
    | nil => simp [encode.items]
    | cons x xs =>
      rw [encode.items,List.foldl_append,List.foldl_append,listOK xs,replay x]
      simp [exec]
  mapOK (xs : List (YamlValue × YamlValue)) (st : CollectionStyle) (t a : Option String) (s : Stack) :
      (encode.pairs xs).foldl exec (some (.mapping st #[] t a :: s)) =
        some (.mapping st xs.toArray t a :: s) := by
    cases xs with
    | nil => simp [encode.pairs]
    | cons entry xs =>
      rcases entry with ⟨k,v⟩
      rw [encode.pairs,List.foldl_append,List.foldl_append,List.foldl_append,
          mapOK xs,replay k,replay v]
      simp [exec]

def decode (xs : List Step) : Option YamlValue :=
  match xs.foldl exec (some []) with
  | some [v] => some v
  | _ => none

theorem leftInverse (v : YamlValue) : decode (encode v) = some v := by
  simp [decode,replay]

/-- Exact public records retain directives and presentation metadata.
Composition clears the anchor table. -/
structure Record where
  steps : List Step
  directives : Array Directive
  comments : Array (YamlPos × Comment)
  spans : Array (YamlPath × YamlPos × YamlPos)

def pack (d : YamlDocument) : Record :=
  ⟨encode d.value, d.directives, d.comments, d.nodePositions⟩

def unpack (r : Record) : Option YamlDocument := do
  let v ← decode r.steps
  return { value := v, directives := r.directives, comments := r.comments,
           nodePositions := r.spans }

def trace (ds : List YamlDocument) := ds.map (fun d => pack d.compose)

theorem sufficient (ds : List YamlDocument) :
    (trace ds).map unpack = (ds.map YamlDocument.compose).map some := by
  simp only [trace, List.map_map]
  apply List.map_congr_left
  intro d _
  simp [Function.comp_def, pack, unpack, leftInverse, YamlDocument.compose]

theorem exact_kernel (xs ys : List YamlDocument) :
    trace xs = trace ys ↔ xs.map YamlDocument.compose = ys.map YamlDocument.compose := by
  constructor
  · intro h
    have eq := congrArg (List.map unpack) h
    rw [sufficient,sufficient] at eq
    have key := congrArg (List.filterMap id) eq
    simpa using key
  · intro h
    have key := congrArg (List.map pack) h
    simpa [trace,Function.comp_def] using key

theorem least {T : Type} (summary : List YamlDocument → T)
    (read : T → List YamlDocument)
    (law : ∀ xs, read (summary xs) = xs.map YamlDocument.compose)
    (xs ys : List YamlDocument) (h : summary xs = summary ys) :
    trace xs = trace ys := by
  apply (exact_kernel xs ys).mpr
  rw [← law,← law,h]

#print axioms replay
#print axioms sufficient
#print axioms exact_kernel
#print axioms least
end DocumentTrace
