import L4YAML.Proofs.Serialization.TraceOf.Converse

open Lean L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf.Converse

private def inspectRow (s : String) : Json :=
  match scanFiltered s with
  | .error _ => Json.mkObj [("scan", toJson false)]
  | .ok ts =>
    Json.mkObj [("scan", toJson true), ("state", toJson (checkFrom {} (tokenEvents ts))),
      ("shape", toJson (checkTokenGrammar ts)), ("parse", toJson (parseStream ts).toOption.isSome),
      ("anchor_alias_events", toJson (tokenEvents ts == [.defineAnchor "a", .useAlias "a"]))]

def main : IO Unit := do
  let rows := ["&a\n*a", "&a\n---", "&a\n...\n&a", "&a [*a]"]
  IO.println (Json.mkObj (rows.map fun s => (s, inspectRow s))).compress
