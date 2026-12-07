import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness
namespace SequenceControl
def cases : List String := [
  "? -\n: a\n", "? - b\n: a\n", "?\n- b\n: a\n",
  "---\n? - b\n: a\n", "? - ? [a]\n    : b\n: c\n",
  "-\n: a\n", "- b\n: a\n", "? - b\n : a\n"]
example : (cases.take 5).all (fun s => (scan s).isOk && (TokenParser.parseYaml s).isOk) := by native_decide
example : (cases.drop 5).all (fun s => !(scan s).isOk && !(TokenParser.parseYaml s).isOk) := by native_decide
def inspect (input : String) : IO Unit := do
  IO.println s!"input={repr input}; scanner={(scan input).isOk}; parser={(TokenParser.parseYaml input).isOk}"
  let mut state := scanSeed input
  for n in [:7] do
    IO.println s!"{n}: col={state.col}, rows={repr state.indents}, marks={repr (markedCols state)}"
    match scanNextToken state with
    | .ok (some after) => state := after
    | _ => break
end SequenceControl
def main : IO Unit := do
  for input in SequenceControl.cases do SequenceControl.inspect input
