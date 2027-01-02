import L4YAML.Parser.Composition
open L4YAML L4YAML.TokenParser
namespace Shadow
def input := "[&a [&a x], *a]"
def shape (v : YamlValue) : String :=
  match v with
  | .scalar s => s.content
  | .sequence _ _ _ _ => "sequence"
  | .mapping _ _ _ _ => "mapping"
  | .alias _ => "alias"

def second (ds : Array YamlDocument) : Option String := do
  let d ← ds[0]?
  match d.value with
  | .sequence _ xs _ _ => return shape (← xs[1]?)
  | _ => none

def result (x : String) : Option String :=
  match parseYaml x with
  | .ok ds => second ds
  | .error _ => none

#eval [input,"[&b [&a x], *a]", "[&a [&b x], *a]", "[&a [x], &a y, *a]"].map fun s => (s,result s)
lemma bad : result input = some "sequence" := by native_decide
lemma control : result "[&b [&a x], *a]" = some "x" ∧
    result "[&a [&b x], *a]" = some "sequence" := by native_decide

/-- Two declarations in source order followed by the use. -/
inductive Atom where | seq | text (x : String)
  deriving DecidableEq
def source (outer inner useName : String) : Option Atom :=
  if inner = useName then some (.text "x")
  else if outer = useName then some .seq else none
def renders : Atom → String
  | .text x => x
  | .seq => "sequence"
def Law (p : String → Option String) :=
  ∀ a b : String, a = "a" → b = "a" →
    p ("[&" ++ a ++ " [&" ++ b ++ " x], *a]") = (source a b "a").map renders

lemma counterexample : ¬ Law result := by
  intro h
  have he : result input = some "x" := h "a" "a" rfl rfl
  rw [bad] at he
  exact (by decide : (some "sequence" : Option String) ≠ some "x") he
#print axioms counterexample
end Shadow
