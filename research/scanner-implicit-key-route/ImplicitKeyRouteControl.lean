import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner
namespace ImplicitKeyRouteControl
def completed : List String := ["k:\n[]: b\n", "k:\n[a]: b\n", "k:\n{a: b}: c\n"]
def truncated : List String := ["k:\n[]", "k:\n[a]", "k:\n{a: b}"]
example : completed.all (fun s => (scan s).isOk && (TokenParser.parseYaml s).isOk) := by native_decide
example : truncated.all (fun s => !(scan s).isOk && !(TokenParser.parseYaml s).isOk) := by native_decide
end ImplicitKeyRouteControl
def main : IO Unit := do
  for s in ImplicitKeyRouteControl.completed ++ ImplicitKeyRouteControl.truncated do
    IO.println s!"{repr s}: scan={(scan s).isOk}; parse={(L4YAML.TokenParser.parseYaml s).isOk}"
