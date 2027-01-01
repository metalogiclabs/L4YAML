import L4YAML.Proofs.Completeness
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

/-- Independent two-production fragment: an anchored scalar followed
by an anchored flow sequence whose only item is the alias *a.
The new binder is visible at sequence START. -/
inductive Name where | a | b

def spelling : Name → String
  | .a => "a"
  | .b => "b"

def render (n : Name) : String := "[&a x, &" ++ spelling n ++ " [*a]]"
def expected (n : Name) : Target :=
  if spelling n = "a" then .containingSequence else .precedingScalar

def returned : List YamlDocument :=
  [{value := .sequence .flow #[.plainScalar "x", .sequence .flow #[.plainScalar "x"]]}]

/-- Closed computation confined to these two inputs. Equality uses
DecidableEq on all YamlDocument fields, including metadata. -/
lemma captured :
    snapshot (render .a) = some returned ∧ snapshot (render .b) = some returned ∧
    sites (render .a) = some ("a","a","a") ∧ sites (render .b) = some ("a","b","a") ∧
    target (render .a) = some (expected .a) ∧ target (render .b) = some (expected .b) := by
  native_decide

def Faithful (p : String → Option (List YamlDocument)) : Prop :=
  ∃ read : List YamlDocument → Target, ∀ n : Name,
    (p (render n)).map read = some (expected n)

theorem collapse {p : String → Option (List YamlDocument)}
    (h : p (render .a) = p (render .b)) : ¬ Faithful p := by
  rintro ⟨read,good⟩
  have bad := (good .a).symm.trans ((congrArg (Option.map read) h).trans (good .b))
  exact (by decide : some (expected .a) ≠ some (expected .b)) bad

theorem public_failure : ¬ Faithful snapshot :=
  collapse (captured.1.trans captured.2.1.symm)

theorem raw_success : ∀ n : Name, target (render n) = some (expected n) := by
  intro n
  cases n
  · exact captured.2.2.2.2.1
  · exact captured.2.2.2.2.2

/-- Localize the defect without running either scanner or parser.
Even the stored tables need not agree. -/
def fragment (s : String) (n : Name) (table : Array (String × YamlValue)) : YamlDocument :=
  { value := .sequence .flow #[.scalar {content := s, style := .plain, anchor := some "a"},
      .sequence .flow #[.alias "a"] none (some (spelling n))]
    anchors := table }

theorem composition_erases (s : String) (t u : Array (String × YamlValue)) :
    (fragment s .a t).compose = (fragment s .b u).compose := by
  first
  | rfl
  | simp [fragment, YamlDocument.compose, YamlValue.resolveAliasesOrdered,
      YamlValue.resolveAliasesOrdered.goList, YamlValue.stripAnchors, YamlValue.stripAnchors.stripList]
#print axioms collapse
#print axioms composition_erases
#print axioms public_failure
#print axioms raw_success

end AliasAudit
