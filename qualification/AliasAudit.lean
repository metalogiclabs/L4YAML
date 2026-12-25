import Tests.Guards.Proofs.IffGapCensus
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
def vals (l : List YamlToken) : Array (Positioned YamlToken) :=
  l.toArray.map fun v => {val := v, pos := {offset := 0, line := 0, col := 0}}
def errorKind (ts : Array (Positioned YamlToken)) : Option Nat :=
  match parseStream ts with
  | .ok _ => none
  | .error e => some e.ctorIdx
def verdict (l : List YamlToken) := (checkFrom {} (tokenEvents (vals l)), errorKind (vals l))
#guard verdict [.streamStart, .anchor "x", .flowSequenceStart, .alias "x", .flowSequenceEnd, .streamEnd] == (true,none)
#guard verdict [.streamStart, .alias "x", .streamEnd] == (false,some 41)
#guard verdict [.streamStart, .anchor "x", .scalar "one" .plain, .documentStart, .alias "x", .streamEnd] == (false,some 41)
#guard verdict [.streamStart, .anchor "x", .scalar "one" .plain, .documentEnd, .alias "x", .streamEnd] == (false,some 41)
#guard verdict [.streamStart, .anchor "x", .scalar "one" .plain, .documentStart, .anchor "x", .flowSequenceStart, .alias "x", .flowSequenceEnd, .streamEnd] == (true,none)
#guard verdict [.streamStart, .anchor "x", .tag "!" "", .flowSequenceStart, .alias "x", .flowSequenceEnd, .streamEnd] == (true,none)
#guard verdict [.streamStart, .tag "!" "", .anchor "x", .flowSequenceStart, .alias "x", .flowSequenceEnd, .streamEnd] == (true,none)
#guard verdict [.streamStart, .key, .alias "x", .streamEnd] == (false,some 30)
#print axioms L4YAML.Tests.Guards.AliasFrontier.parser_noAlias
#print axioms L4YAML.Tests.Guards.AliasFrontier.refused
#print axioms L4YAML.Tests.Guards.IffGapCensus.shapeAt_41
#print axioms L4YAML.Tests.Guards.IffGapCensus.shapeAt_28
#eval L4YAML.Tests.Guards.IffGapCensus.expectedLeaves
open Lean Elab Command Meta in
run_cmd do
  let a ← liftCoreM (collectAxioms ``L4YAML.Tests.Guards.IffGapCensus.shapeAt_41)
  let b ← liftCoreM (collectAxioms ``L4YAML.Tests.Guards.IffGapCensus.shapeAt_39)
  let c ← liftCoreM (collectAxioms ``L4YAML.Tests.Guards.IffGapCensus.shapeAt_31)
  let union := b ++ c
  let extra := a.filter (fun n => !union.contains n)
  logInfo m!"shape.41 axioms={a.size}; outside existing shape.31/39={extra.size}"
  unless extra.isEmpty do throwError "new axiom dependency: {extra}"
