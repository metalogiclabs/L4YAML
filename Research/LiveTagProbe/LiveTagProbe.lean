import L4YAML.Parser.Composition
import L4YAML.Parser.IndexedComposition
import L4YAML.Output.Dump
import L4YAML.Schema.Schema
open L4YAML L4YAML.TokenParser L4YAML.Dump Lean

def describe (d : YamlDocument) : Json :=
  let fields := match d.value with
    | .scalar s => [("tag", toJson s.tag), ("content", toJson s.content),
        ("schema", toJson (reprStr (Schema.scalarType s)))]
    | _ => [("value", toJson (reprStr d.value))]
  Json.mkObj (fields ++ [("directives",toJson (reprStr d.directives))])
def main : IO Unit := do
  let sources := ["%TAG !! !!\n---\n!!null null", "%TAG !! !!\n---\n!!bool true",
    "%TAG !! !!\n---\n!!int 5", "%TAG !! !!\n---\n!!float 1.5",
    "!!int 5", "!<tag:yaml.org,2002:int> 5", "!local 5"]
  let configs : List (String × DumpConfig) := [("default",{}),("keep",{plainCoreScalars:=false}),
    ("verbatim",{verbatimTags:=true}),("both",{verbatimTags:=true,plainCoreScalars:=false})]
  let mut rows := #[]
  for src in sources do
    let .ok doc := parseYamlSingleRaw src | throw (IO.userError "source rejected")
    let .ok ix := Indexed.parseYamlSingleRawIx src | throw (IO.userError "indexed source rejected")
    let mut results := #[]
    for (name,cfg) in configs do
      let out := dumpDocument doc cfg
      let .ok after := parseYamlSingleRaw out | throw (IO.userError "dump rejected")
      results := results.push <| Json.mkObj [("config",toJson name),("output",toJson out),("after",describe after)]
    rows := rows.push <| Json.mkObj [("source",toJson src),("before",describe doc),
      ("parsers_agree",toJson (doc == ix)),("results",toJson results)]
  IO.println (toJson rows).compress
