import L4YAML.Parser.Composition
import L4YAML.Parser.IndexedComposition
import L4YAML.Output.Dump
import L4YAML.Schema.Schema
open L4YAML L4YAML.Dump L4YAML.TokenParser Lean

partial def storedTags : YamlValue → Json
  | .scalar s => Json.arr #[.str "s",toJson s.tag]
  | .alias n => Json.arr #[.str "a",toJson n]
  | .sequence _ xs t _ => Json.arr #[.str "q",toJson t,.arr (xs.map storedTags)]
  | .mapping _ items t _ => Json.arr #[.str "m",toJson t,.arr (items.map (fun (k,v) => Json.arr #[storedTags k,storedTags v]))]

def docView (d : YamlDocument) : Json := Json.mkObj [
  ("tags",storedTags d.value),("value",toJson (reprStr d.value)), ("directives",toJson (reprStr d.directives)),
  ("schema",toJson (reprStr (Schema.resolve d.value))), ("anchors", toJson (reprStr d.anchors))]

def parseView (s : String) : Json := match parseYamlRaw s with
  | .error e => Json.mkObj [("error",toJson (reprStr e))]
  | .ok ds => toJson (ds.map docView)

def emit (src : String) : IO Unit := do
  let .ok ds := parseYamlRaw src | throw <| IO.userError "input rejected by raw parser"
  let .ok ix := Indexed.parseYamlRawIx src | throw <| IO.userError "input rejected by indexed parser"
  let .ok cs := parseYamlWithComments src | throw <| IO.userError "input rejected by comment parser"
  let modes : List (String × DumpConfig) := [("default",{}),("keep",{plainCoreScalars := false}),
    ("verbatim",{verbatimTags := true}),("both",{verbatimTags := true,plainCoreScalars := false})]
  let mut rows := #[]
  for (mode,cfg) in modes do
    for (variant, docs) in [("original",ds),("stripped",ds.map fun d => {d with directives := #[]}),
        ("rebound",ds.map fun d => {d with directives := #[.tag "!!" "tag:changed.example,2026:"]}),
        ("indexed",ix),("comments",cs)] do
      let out := if variant == "comments" then dumpDocumentsWithComments docs cfg else dumpDocuments docs cfg
      rows := rows.push <| Json.mkObj [("mode",toJson mode),("variant",toJson variant),
        ("out",toJson out),("reparse",parseView out)]
  IO.println <| (Json.mkObj [("input",toJson src),("original",toJson (ds.map docView)),("rows",toJson rows)]).compress

def main (args : List String) : IO Unit := do
  for src in args do emit src
