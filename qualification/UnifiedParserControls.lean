import UniversalParserPaid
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
