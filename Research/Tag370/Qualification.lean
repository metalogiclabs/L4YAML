import L4YAML.Parser.Composition
import L4YAML.Parser.IndexedComposition
import L4YAML.Output.Dump
import L4YAML.Output.Events
import L4YAML.Schema.Schema

open L4YAML L4YAML.TokenParser L4YAML.Dump Lean

private def checked {α : Type} (e : Except ScanError α) : IO α :=
  match e with
  | .ok x => pure x
  | .error err => throw (IO.userError (reprStr err))

private def modes : List (String × DumpConfig) :=
  [("default", {}), ("keep", { plainCoreScalars := false }),
   ("verbatim", { verbatimTags := true }),
   ("both", { verbatimTags := true, plainCoreScalars := false })]

def main (args : List String) : IO Unit := do
  let [src] := args | throw <| IO.userError "expected one YAML document"
  let a ← checked (parseYamlSingleRaw src)
  let b ← checked (Indexed.parseYamlSingleRawIx src)
  let c ← checked (parseYamlWithComments src)
  let (some doc) := c[0]? | throw <| IO.userError "missing comment-aware document"
  let mut rows := #[]
  for (mode,cfg) in modes do
    let legacy := dumpDocument a cfg
    let indexed := dumpDocument b cfg
    let comments := dumpDocumentWithComments doc cfg
    let parsed ← checked (parseYamlSingleRaw legacy)
    let parsedIx ← checked (Indexed.parseYamlSingleRawIx indexed)
    rows := rows.push <| Json.mkObj [("mode",toJson mode),("legacy",toJson legacy),
      ("indexed",toJson indexed),("comments",toJson comments),
      ("reparse_agrees",toJson (parsed == parsedIx))]
  let scalar := match a.value with | .scalar s => some s | _ => none
  IO.println <| (Json.mkObj [("parse_agrees",toJson (a == b)),("rows",toJson rows),
    ("events",toJson (Events.emitValue a.value)),("tag",toJson (scalar.bind (·.tag))),
    ("schema_int",toJson (scalar.any fun s => (Schema.scalarType s).isInt)),
    ("schema_str",toJson (scalar.any fun s => (Schema.scalarType s).isStr))]).compress
