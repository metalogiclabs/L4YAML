import L4YAML.Parser.Composition
import L4YAML.Schema.Schema
import Lean
open L4YAML L4YAML.TokenParser

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let s := line.trimAscii.toString
    let .ok r := parseYamlSingleRaw s | throw (IO.userError s)
    let .ok v := parseYamlSingle s | throw (IO.userError s)
    let .ok ds := parseYamlWithComments s | throw (IO.userError s)
    let some d := ds[0]? | throw (IO.userError s)
    unless d.value == v do throw (IO.userError "commented parse differs")
    let answers := [s,reprStr r.value,reprStr (d.comments.map fun p => p.2.text),
                    reprStr v,reprStr (Schema.resolve v)]
    IO.println ("ROW " ++ (Lean.toJson answers).compress)
