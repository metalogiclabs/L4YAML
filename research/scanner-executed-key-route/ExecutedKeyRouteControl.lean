import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace ExecutedKeyRouteControl
def inputs : List String := ["k:\n[]: b\n", "k:\n[a]: b\n", "k:\n{a: b}: c\n"]
example : inputs.all (fun s => (scan s).isOk && (TokenParser.parseYaml s).isOk) := by native_decide
def inspect (input : String) : IO Unit := do
  IO.println (repr input)
  let mut state := scanSeed input
  for n in [:12] do
    match scanNextToken state with
    | .ok (some next) =>
      if state.flowLevel > 0 && next.flowLevel == 0 then
        IO.println s!"outer close at step{n}: col={next.col}; peek={repr next.peek?}; marks={repr (L4YAML.Proofs.RegisterWitness.markedCols next)}"
        match scanNextToken_preprocess next with
        | .ok (some (prep,c)) => IO.println s!"next actual dispatch={c}; col={prep.col}; top={prep.currentIndent}"
        | _ => pure ()
      state := next
    | _ => break
end ExecutedKeyRouteControl
def main : IO Unit := do
  for s in ExecutedKeyRouteControl.inputs do ExecutedKeyRouteControl.inspect s
