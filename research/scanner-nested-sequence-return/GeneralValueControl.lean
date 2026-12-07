import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

def main : IO Unit := do
  let cases := [("baseline","? - [a]: b\n: c\n"),
    ("flow-value","? - [a]: [b]\n: c\n"),
    ("anchored-flow-value","? - [a]: [&v b]\n: c\n"),
    ("alias-flow-value","? - [&a a]: [*a]\n: c\n"),
    ("anchor-value","? - [a]: &v b\n: c\n"),
    ("alias-value","? - [&a a]: *a\n: c\n"),
    ("block-value","? - [a]: |\n      text\n: c\n"),
    ("property-before-key","? - &k [a]: b\n: c\n")]
  let mut accepted : Nat := 0
  let mut outside : Nat := 0
  for (name,text) in cases do
    let ok := (scan text).isOk && (L4YAML.TokenParser.parseYaml text).isOk
    let mut state:=scanSeed text
    let mut keyFresh:=true
    let mut keySeen:=false
    let mut colonSeen:=false
    let mut valueSeen:=false
    let mut leafCovered:=false
    let mut valueChar:='?'
    for _ in List.range ((text.utf8ByteSize+1)*4) do
      match scanNextToken state with
      | .error _ => break
      | .ok none => break
      | .ok (some after) =>
        match scanNextToken_preprocess state with
        | .ok (some (prep,ch)) =>
          if colonSeen && !valueSeen then
            valueSeen:=true
            valueChar:=ch
            let active:=if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep
            leafCovered:=!(['&','*','!','|','>'].contains ch) && (scanNextToken_dispatchContent active ch).isOk
          if !keySeen && state.flowLevel==0 && after.flowLevel>0 then
            keySeen:=true
            keyFresh:=prep.simpleKey.pos==prep.currentPos
          if !colonSeen && ch==':' && !prep.inFlow && (scanValueClearKey prep).simpleKey.possible && prep.simpleKey.pos.offset<prep.offset then
            colonSeen:=true
        | _ => pure ()
        state:=after
    if ok then accepted:=accepted+1
    let uncovered:=ok && (!keyFresh || !leafCovered)
    if uncovered then outside:=outside+1
    let events:=(scan text).toOption.map fun tokens => (L4YAML.Proofs.Serialization.TokenEvents.goOut tokens.toList []).1
    IO.println s!"next-coverage:name={name};accepted={ok};fresh-flow-key={keyFresh};value={valueChar};current-leaf-guards={leafCovered};outside-current-producers={uncovered};events={repr events}"
  IO.println s!"Next coverage boundary:inputs={cases.length};accepted={accepted};accepted-outside-current-producers={outside}"
  unless accepted==8 && outside==7 do throw (IO.userError "coverage prediction refuted;inspect exact case output")
