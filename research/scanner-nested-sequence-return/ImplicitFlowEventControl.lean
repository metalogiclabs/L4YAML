import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Serialization.TokenEvents
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed

def implicitFlowInput (nested landed : Bool) (key : String) : String :=
  if nested then
    if landed then s!"?\n  ?\n  - {key}: b\n  - {key}: d\n  : e\n: f\n"
    else s!"? ? - {key}: b\n    - {key}: d\n  : e\n: f\n"
    else if landed then s!"?\n- {key}: b\n- {key}: d\n: e\n"
    else s!"? - {key}: b\n  - {key}: d\n: e\n"

def main : IO Unit := do
  let mut inputs : Nat := 0
  let mut accepted : Nat := 0
  let mut closes : Nat := 0
  let mut eventful : Nat := 0
  let mut preserved : Nat := 0
  let mut changed : Nat := 0
  for nested in [false,true] do
    for landed in [false,true] do
      for key in ["[a]","[&a a]","{a: &b b}"] do
        let text := implicitFlowInput nested landed key
        inputs := inputs+1
        if !(scan text).isOk || !(L4YAML.TokenParser.parseYaml text).isOk then
          IO.println s!"REFUSED input:{repr text}"
          continue
        accepted := accepted+1
        let mut state := scanSeed text
        let mut atOpen : Option ScannerState := none
        for _ in List.range ((text.utf8ByteSize+1)*4) do
          match scanNextToken state with
          | .error error => throw (IO.userError s!"accepted step failed:{repr error}")
          | .ok none => break
          | .ok (some after) =>
            if state.flowLevel==0 && after.flowLevel>0 then atOpen := some state
            if state.flowLevel>0 && after.flowLevel==0 then
              closes := closes+1
              let original ← match atOpen with
                | some original => pure original
                | none => throw (IO.userError "unmatched outer close")
              let beforeEvents := (goOut original.tokens.toList []).1
              let afterEvents := (goOut after.tokens.toList []).1
              unless beforeEvents.IsPrefix afterEvents do throw (IO.userError "actual event prefix lost")
              let delta := afterEvents.drop beforeEvents.length
              if !delta.isEmpty then eventful := eventful+1
              if beforeEvents != afterEvents then changed := changed+1
              if after.indents==original.indents && after.pendingKeys==original.pendingKeys then preserved := preserved+1
              else throw (IO.userError "actual flow changed original rows/marks")
              IO.println s!"flow-close:nested={nested};landed={landed};key={key};before={repr beforeEvents};delta={repr delta};after={repr afterEvents}"
              atOpen := none
            state := after
  IO.println s!"Implicit flow event control:inputs={inputs};accepts={accepted};outer_closes={closes};eventful_closes={eventful};unchanged_rows_marks={preserved};event_prefix_changes={changed}"
  unless inputs==12 && accepted==12 && closes==24 && eventful==16 && preserved==24 && changed==16 do
    throw (IO.userError "flow event control cardinality failed")
