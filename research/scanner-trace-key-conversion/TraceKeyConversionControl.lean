import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner
namespace TraceKeyConversionControl
def inputs : List String := [
  "k:\n[]: b\n", "k:\n[a]: b\n", "k:\n{a: b}: c\n",
  "k:\n[[a],{b: c}]: d\n", "k:\n[&x a, *x]: b\n",
  "k:\n[!t a]: b\n", "k:\n[\"a\",'b']: c\n",
  "k:\n[a,\n b]: c\n", "k:\n  [a,\n   b]\n"]
example : ((inputs.take 7) ++ (inputs.drop 8)).all
    (fun s => (scan s).isOk && (TokenParser.parseYaml s).isOk) := by native_decide
example : ((inputs.drop 7).take 1).all
    (fun s => !(scan s).isOk && !(TokenParser.parseYaml s).isOk) := by native_decide
end TraceKeyConversionControl
def main : IO Unit := do
  for s in TraceKeyConversionControl.inputs do
    IO.println s!"{repr s}: scan={(scan s).isOk}; parse={(L4YAML.TokenParser.parseYaml s).isOk}; events={repr ((scan s).toOption.map L4YAML.Proofs.Serialization.TokenEvents.tokenEvents)}"
