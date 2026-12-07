import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness
namespace QuestionHistoryControl
def candidates : List String := [
  "k:\n? [a]\n: b\n",
  "k:\n? ? [a]\n  : b\n: c\n",
  "---\nk:\n? [a]\n: b\n",
  "k:\n? - b\n: a\n",
  "k:\n? a\n: b\n? [c]\n: d\n",
  "k:\n? [a]\n : b\n",
  "k:\n? - b\n : a\n"]
example : (candidates.take 5).all (fun s => (scan s).isOk && (TokenParser.parseYaml s).isOk) := by native_decide
example : (candidates.drop 5).all (fun s => !(scan s).isOk && !(TokenParser.parseYaml s).isOk) := by native_decide
def inspect (input : String) : IO Unit := do
  IO.println s!"{repr input}: scanner={(scan input).isOk}; parser={(TokenParser.parseYaml input).isOk}"
  let mut state := scanSeed input
  for n in [:5] do
    match scanNextToken_preprocess state with
    | .ok (some (prep,c)) =>
      IO.println s!"{n}: next={c}; top={state.currentIndent}; prepCol={prep.col}; rows={state.indents.size}; marks={repr (markedCols state)}"
    | _ => pure ()
    match scanNextToken state with
    | .ok (some after) => state := after
    | _ => break
end QuestionHistoryControl
def main : IO Unit := do
  for s in QuestionHistoryControl.candidates do QuestionHistoryControl.inspect s
