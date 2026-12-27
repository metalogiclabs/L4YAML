import VerifiedParser
import L4YAML.Parser.IndexedComposition

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.CharPredicates L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse

namespace L4YAML.DirectiveName

/-- [82–84] Every directive consumes at least one ns-char after '%'. -/
theorem nonempty {rest : List Char} {col : Nat} {z : SurfPos}
    (h : SLDirective ⟨'%' :: rest, col⟩ z) :
    ∃ t, GChar isNsChar ⟨rest, col + 1⟩ t := by
  cases h with
  | yaml => exact ⟨_, .mk _ _ _ (DocBridge.isNsChar_of_bool _ (by decide))⟩
  | tag => exact ⟨_, .mk _ _ _ (DocBridge.isNsChar_of_bool _ (by decide))⟩
  | reserved _ _ _ _ _ hp _ _ _ _ _ =>
    cases hp with
    | mk _ _ _ hh _ => exact ⟨_,hh⟩

theorem emptyNameRejected (z : SurfPos) :
    ¬ SLDirective ⟨['%', '\n', '-', '-', '-'], 0⟩ z := by
  intro h
  obtain ⟨_,hc⟩ := nonempty h
  cases hc with
  | mk _ _ _ hs => exact hs.1 ((isLineBreak_iff '\n').mp rfl)

-- The same public parser and language as Section 7.7, without a preflight check.
theorem parse_iff_grammar (input : String) :
    (∃ docs, parseYaml input = .ok docs) ↔
      ExactSurfaceLanguage input ∧ TraceWellFormed input :=
  Section77.parse_iff_grammar input

#print axioms nonempty
#print axioms emptyNameRejected
#print axioms parse_iff_grammar
end L4YAML.DirectiveName

def verify (input : String) (expected : Bool) : IO Unit := do
  let a := (parseYaml input).isOk
  let b := (TokenParser.Indexed.parseYamlIx input).isOk
  unless a == expected && b == expected do
    throw (IO.userError s!"{repr input} legacy={a} indexed={b} expected={expected}")

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture list")
  let files := (← IO.FS.lines root).map System.FilePath.mk
  unless files.size == 402 do throw (IO.userError s!"fixtures {files.size}")
  for file in files do
    let fail ← (file.withFileName "error").pathExists
    verify (← IO.FS.readFile file) (!fail)
  let mut total := 0
  for pre in ["","\uFEFF","# note\n","---\nx\n...\n","%a\n"] do
    for nl in ["\n","\r","\r\n"] do
      for name in [""," ","\t"," foo","a","λ","YAML 1.2","TAG ! !"] do
        verify (pre ++ "%" ++ name ++ nl ++ "---") (![""," ","\t"," foo"].contains name)
        total := total+1
  for input in ["'% '","\"%\"","|\n  %\n","# %\n"] do verify input true
  verify "%" false
  let w := "%\n---"
  for i in [:w.length] do
    verify (String.ofList (w.toList.eraseIdx i)) (i == 0)
  IO.println s!"fixtures={files.size} directive cases={total} deletions=5"
