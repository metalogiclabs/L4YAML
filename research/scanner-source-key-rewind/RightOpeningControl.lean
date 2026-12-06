import FrozenRootQuestionControl
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
namespace RightOpeningControl
def test (input : String) : Bool :=
  match prefixAt input 1 with
  | none => false
  | some sc => match scanNextToken_preprocess sc with
    | .ok (some (prep,_)) =>
      if sc.explicitKeyCol ≤ sc.currentIndent ∧ sc.currentIndent < (prep.col : Int) then
        prep.indents == sc.indents && prep.pendingKeys == sc.pendingKeys
      else false
    | _ => false
#guard test "? [a]\n: b\n"
#guard (prefixAt "?\t[a]\n: b\n" 1).isNone
#guard (scan "?\t[a]\n: b\n").isOk == false
#guard test "?\n [a]\n: b\n"
#guard !(test "?\n[a]: b\n")
end RightOpeningControl
