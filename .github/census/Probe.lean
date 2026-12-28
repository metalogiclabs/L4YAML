import L4YAML.Parser.Composition
import L4YAML.Schema.Schema
import Lean
open L4YAML L4YAML.TokenParser

def ringTail : Nat → YamlValue → Bool
  | 0, .alias "a" => true
  | n+1, .sequence _ xs _ none => xs.size == 1 && ringTail n xs[0]!
  | _, _ => false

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
    if s.startsWith "&a " then
      let .sequence _ xs _ (some "a") := r.value | throw (IO.userError "root")
      let depth := (s.toList.filter (· == '[')).length
      unless xs.size == 1 && ringTail (depth-1) xs[0]! do throw (IO.userError "back edge")
    let answers := [s,reprStr r.value,reprStr (d.comments.map fun p => p.2.text),
                    reprStr v,reprStr (Schema.resolve v)]
    IO.println ("ROW " ++ (Lean.toJson answers).compress)
