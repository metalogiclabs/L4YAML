module

public import L4YAML.Output.EventsIx
public import L4YAML.Parser.Composition
public meta import L4YAML.Output.EventsIx
public meta import L4YAML.Parser.Composition

@[expose] public section Blanket

namespace Tests.AdversarialInstantiation.MarkedStreamAgreement

/-! Exercise marked-stream projection independently before using the proof,
    with every token constructor, short arbitrary tapes, all stream states,
    cursor boundaries, fuels 0–3 and empty/nonempty accumulators. -/

open L4YAML L4YAML.Events

def same (a b : Except ScanError (Array YamlDocument)) : Bool :=
  match a,b with
  | .ok a,.ok b => a == b
  | .error a,.error b => a == b
  | _,_ => false

def alphabet : List YamlToken :=
  [.streamStart,.streamEnd,.placeholder,.versionDirective 1 2,.tagDirective "!h!" "tag:example.com,2026:",
   .documentStart,.documentEnd,.blockSequenceStart,.blockMappingStart,.blockEnd,.blockEntry,.key,.value,
   .flowSequenceStart,.flowSequenceEnd,.flowMappingStart,.flowMappingEnd,.flowEntry,.anchor "a",.alias "a",.tag "!" "t",
   .scalar "" .plain,.scalar "x" .plain,.scalar "x" .doubleQuoted,.comment "comment"]

def rows : List (List YamlToken) :=
  [[]] ++ alphabet.map (fun t => [t]) ++ alphabet.flatMap (fun t => alphabet.map (fun u => [t,u]))

def statePair : List (TokenParser.StreamState × TokenParser.Indexed.StreamState) :=
  [(.initial,.initial),(.afterDocument,.afterDocument),(.afterDocumentEnd,.afterDocumentEnd)]

def accums : List (Array MarkedDoc) := [#[], #[{doc := {value := YamlValue.plainScalar "sentinel"}, explicitStart := true, explicitEnd := false}]]

def probe : IO UInt32 := do
  let mut n := 0
  for row in rows do
    let tokens := row.toArray.map fun v => ({ pos := default, val := v } : Positioned YamlToken)
    let ts : L4YAML.Indexed.TokenStream "" := {tokens := row.toArray.map fun t => ⟨default,t,default,by decide,by decide⟩}
    for pos in [:row.length+2] do
      let ps : TokenParser.ParseState := {tokens := tokens,pos := pos}
      let ix : TokenParser.Indexed.ParseStateIx "" := {tokens := ts,pos := pos}
      for (ss,six) in statePair do
        for fuel in [:4] do
          for acc in accums do
            let a := (parseStreamMarkedLoop ps acc ss fuel).map (·.map MarkedDoc.doc)
            let b := TokenParser.parseStreamLoop ps (acc.map MarkedDoc.doc) ss fuel
            let c := (parseStreamMarkedLoopIx ix acc six fuel).map (·.map MarkedDoc.doc)
            let d := TokenParser.Indexed.parseStreamLoop ix (acc.map MarkedDoc.doc) six fuel
            unless same a b && same c d do
              IO.eprintln s!"REFUTED: {repr row}, pos={pos}, fuel={fuel}, state={repr ss}, acc={acc.size}"
              return 1
            n := n + 2
  IO.println s!"Both marked-loop projections: {n} passed, 0 refuted"
  return 0

/--
info: Both marked-loop projections: 123696 passed, 0 refuted
---
info: 0
-/
#guard_msgs in
#eval probe

end Tests.AdversarialInstantiation.MarkedStreamAgreement

end Blanket
