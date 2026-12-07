import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner
namespace FlowMotionControl
def accepted : List String := ["[]\n", "[a]\n", "[[a],{b: c}]\n", "k:\n[a]: b\n", "k:\n[]: b\n", "? ? [a]\n  : b\n: c\n", "[&a b,*a]\n"]
def refused : List String := ["[a", "k:\n[a]", "[[a]\n"]
example : accepted.all (fun s => (scan s).isOk && (TokenParser.parseYaml s).isOk) := by native_decide
example : refused.all (fun s => !(scan s).isOk && !(TokenParser.parseYaml s).isOk) := by native_decide
end FlowMotionControl
def main : IO Unit := do
  for s in FlowMotionControl.accepted ++ FlowMotionControl.refused do
    IO.println s!"{repr s}: scan={(scan s).isOk}; parse={(L4YAML.TokenParser.parseYaml s).isOk}"
