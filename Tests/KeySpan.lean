import L4YAML.Output.EventsIx
import L4YAML.Parser.Composition
open L4YAML

def main (args : List String) : IO Unit := do
  let fixed := args == ["fixed"]
  let mut total := 0
  let mut errors := 0
  for c in ['a', 'λ', '🚀'] do
    for n in [1023, 1024, 1025, 1026] do
      let k := String.ofList (List.replicate n c)
      let q := String.ofList (List.replicate (n - 2) c)
      let p := String.ofList (List.replicate (n - 1) c)
      let short := !fixed || decide (n ≤ 1024)
      for (name, y, expected) in [
        ("block", k ++ ": v", short), ("witness", k ++ ":", short),
        ("anchor", "&x " ++ String.ofList (List.replicate (n-3) c) ++ ": v", short),
        ("tag", "!t " ++ String.ofList (List.replicate (n-3) c) ++ ": v", short),
        ("escape", "\"\\u0061" ++ String.ofList (List.replicate (n-8) c) ++ "\": v", short),
        ("comment", "a: x #" ++ k, true), ("pair", "[" ++ k ++ ": v]", short),
        ("nested", "x:\n  " ++ k ++ ": v", short), ("space", p ++ " : v", short),
        ("quoted", "\"" ++ q ++ "\": v", short), ("collection", "[" ++ q ++ "]: v", short),
        ("explicit", "? " ++ k ++ "\n: v", true), ("value", "k: " ++ k, true),
        ("explicit pair", "[? " ++ k ++ " : v]", true),
        ("flow map", "{" ++ k ++ ": v}", true)] do
        let a := (TokenParser.parseYaml y).isOk
        let b := (TokenParser.Indexed.parseYamlIx y).isOk
        total := total + 1
        IO.println s!"SPAN {c} {name} {n} {expected} {a} {b}"
        if a != expected || b != expected then
          errors := errors + 1
          IO.println s!"MISMATCH {name} {n} {c}"
  IO.println s!"{total} pairs, {errors} mismatches"
  unless total == 180 && errors == 0 do throw (IO.userError "unexpected boundary")
