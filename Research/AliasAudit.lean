import L4YAML.Parser.Composition
open L4YAML L4YAML.TokenParser
namespace AliasAudit

def cycle := "[&a x, &a [*a]]"
def sharing := "[&a x, &b [*a]]"
def selfRef := "&a [*a]"

def snapshot (x : String) := match parseYaml x with
  | .error _ => none
  | .ok ds => some ds.toList

#eval snapshot cycle
#eval snapshot sharing
#eval snapshot selfRef

/-- Projection of the two binding sites and one use in this fragment.
Each path is implicit in the pattern, independent of the name comparison. -/
def sites (x : String) : Option (String × String × String) := do
  let .ok ds := parseYamlRaw x | none
  let [d] := ds.toList | none
  let .sequence _ xs _ _ := d.value | none
  let [.scalar s, .sequence _ ys _ (some b)] := xs.toList | none
  let [.alias u] := ys.toList | none
  let some a := s.anchor | none
  return (a,b,u)

inductive Target where
  | precedingScalar
  | containingSequence
  deriving DecidableEq, Repr

/-- YAML 1.2.2 sections 3.2.2.2 and 7.1. The collection starts before its item. -/
def target (x : String) : Option Target := do
  let (a,b,u) ← sites x
  if u = b then some .containingSequence
  else if u = a then some .precedingScalar else none

#eval (sites cycle,sites sharing,target cycle,target sharing)
#eval (snapshot cycle == snapshot sharing)

end AliasAudit
