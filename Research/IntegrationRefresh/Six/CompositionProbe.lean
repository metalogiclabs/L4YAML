import L4YAML.Output.Dump
import L4YAML.Parser.Composition
import L4YAML.Schema.Schema
open L4YAML L4YAML.Dump L4YAML.TokenParser

def main : IO Unit := do
  let directive := "%TAG !c! tag:yaml.org,2002:\n"
  let mut failures := 0
  let mut passed := 0
  for (tag, spelling) in [("int","1_000"), ("int","012"), ("int","0xFF"), ("str","1."), ("float","1."), ("float","1_0.5")] do
    for container in ["", "seq", "map"] do
      let scalar := "!c!" ++ tag ++ " " ++ spelling
      let node := if container == "" then scalar else if container == "seq" then "[" ++ scalar ++ "]" else "{v: " ++ scalar ++ "}"
      let body := "---\n" ++ node
      for retain in [false,true] do
        let cfg : DumpConfig := {plainCoreScalars := !retain}
        let ok := match parseYamlSingle (directive ++ body) with
          | .error _ => false
          | .ok before => match parseYamlSingle (dump before cfg) with
            | .ok after => Schema.resolve before == Schema.resolve after
            | _ => false
        if !ok then
          failures := failures + 1
          IO.println s!"FAIL {tag} {spelling} {container} {retain}"
        else passed := passed + 1
      if (parseYamlSingle (directive ++ directive ++ body)).isOk then
        failures := failures + 1
        IO.println s!"FAIL duplicate {node}"
      else passed := passed + 1
  IO.println s!"{passed} passed, {failures} failed"
  if failures != 0 then throw <| IO.userError "combined semantic checks failed"
