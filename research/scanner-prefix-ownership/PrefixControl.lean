import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
namespace PrefixControl
def positives : List String := [
  "? [a]\n: b\n",
  "---\n? [a]\n: b\n",
  "---\n? ? [a]\n  : b\n: c\n",
  "%TAG !e! tag:example.com,2026:\n---\n? [a]\n: b\n"]
def negatives : List String := [
  "--- ? a\n: b\n", "--- ? a\n    : b\n",
  "--- - a\n    - b\n", "--- a: b\n"]
example : positives.all (fun s => (scan s).isOk && (TokenParser.parseYaml s).isOk) := by native_decide
example : negatives.all (fun s => !(scan s).isOk && !(TokenParser.parseYaml s).isOk) := by native_decide
def inspect (input : String) : IO Unit := do
  let mut state := scanSeed input
  for n in [:4] do
    IO.println s!"{n}: col={state.col}, flow={state.flowLevel}, events={repr (goOut state.tokens.toList []).1}"
    match scanNextToken state with
    | .ok (some after) => state := after
    | _ => break
end PrefixControl
def main : IO Unit := do
  IO.println "Prefix controls: 4 accepted / 4 refused; no semantic witness oracle"
  PrefixControl.inspect "---\n? ? [a]\n  : b\n: c\n"
