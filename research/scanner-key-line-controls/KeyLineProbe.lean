import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner
namespace KeyLineProbe
def cases : List String := [
  "\"a\n b\": c\n", "'a\n b': c\n", "\"a\nb\": c\n",
  "k:\n[\"a\n b\"]: c\n", "k:\n[\n a]: b\n",
  "k:\n[a,\n b]: c\n", "k:\n[ a,\n   b ]: c\n",
  "[a,\n b]: c\n", "[\n a\n]: b\n",
  "? [a,\n   b]\n: c\n"]
example : (cases.take 9).all (fun s => !(scan s).isOk && !(TokenParser.parseYaml s).isOk) := by native_decide
example : (cases.drop 9).all (fun s => (scan s).isOk && (TokenParser.parseYaml s).isOk) := by native_decide
end KeyLineProbe
def main : IO Unit := do
  for s in KeyLineProbe.cases do
    IO.println s!"{repr s}: scan={(scan s).isOk}; parse={(L4YAML.TokenParser.parseYaml s).isOk}"
    if (scan s).isOk then IO.println s!"tokens={repr ((scan s).toOption.map (fun ts => ts.toList.map (fun t => (t.pos.line,t.pos.col,t.val))))}"
