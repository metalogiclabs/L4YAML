import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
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
  let mut count:=0
  for n in [false,true] do
    for b in [false,true] do
      for v in [false,true] do
        let value:=if v then "[&v b]" else "[*a]"
        let text:=(implicitFlowInput n b "[&a a]").replace ": b\n" s!": {value}\n"
        unless (scan text).isOk && (TokenParser.parseYaml text).isOk do throw (IO.userError s!"refuted {repr text}")
        let mut st:=scanSeed text
        let mut k:=0
        for _ in List.range 32 do
          match scanNextToken st with
          | .ok (some after) =>
            let pair:=(scanNextToken_preprocess st).toOption.join
            if n && !b && v then IO.println s!"k={k};peek={repr (pair.map (·.2))};offset={st.offset};flow={st.flowLevel};marks={repr (L4YAML.Proofs.RegisterWitness.markedCols st)}"
            st:=after
            k:=k+1
          | _ => break
        let events:=((scan text).toOption.getD #[]).toList
        IO.println s!"Flow-value control:nested={n};landed={b};anchorValue={v};accepted=true;events={repr (goOut events []).1}"
        count:=count+1
  unless count==8 do throw (IO.userError "coverage count changed")
