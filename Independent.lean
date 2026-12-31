import L4YAML.Output.JsonIx
import L4YAML.Output.EventsIx
import L4YAML.Config.Limits
import Lean.Data.Json
open L4YAML L4YAML.Events L4YAML.Json L4YAML.TokenParser L4YAML.TokenParser.Indexed

def out {ε α : Type} : Except ε α → Option α
  | .error _ => none
  | .ok a => some a

def main (args : List String) : IO Unit := do
  for path in args do
    let s ← IO.FS.readFile path
    let a := out (parseYaml s)
    let b := out (parseYamlSafe s)
    let result := (out (streamToJson s),out (streamToJsonIx s),
      (out (streamToEvents s) == out (streamToEventsIx s)),a.isSome,b.isSome,a == b)
    IO.println ("OBS " ++ (Lean.toJson result).compress)
