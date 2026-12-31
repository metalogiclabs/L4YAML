import L4YAML.Parser.Composition
import Lean.Data.Json
open L4YAML L4YAML.TokenParser
namespace OutputAudit

abbrev Result := Except ScanError (Array YamlDocument)
def erase : Result → Result
  | .error e => .error e
  | .ok _ => .ok #[]

def count : Result → Option Nat
  | .ok docs => some docs.size
  | .error _ => none

theorem preservesSuccess (s : String) :
    (∃ docs, erase (parseYaml s) = .ok docs) ↔ (∃ docs, parseYaml s = .ok docs) := by
  cases parseYaml s <;> simp [erase]

theorem preservesContract (spec : String → Prop)
    (h : ∀ s, (∃ docs, parseYaml s = .ok docs) ↔ spec s) (s : String) :
    (∃ docs, erase (parseYaml s) = .ok docs) ↔ spec s :=
  (preservesSuccess s).trans (h s)

theorem differs : count (parseYaml "a") = some 1 ∧
    count (erase (parseYaml "a")) = some 0 := by native_decide

#print axioms preservesSuccess
#print axioms preservesContract
#print axioms differs
end OutputAudit

open OutputAudit
def main (args : List String) : IO Unit := do
  for name in args do
    let s ← IO.FS.readFile name
    let r := parseYaml s
    IO.println ("ROW " ++ (Lean.toJson [count r, count (erase r)]).compress)
