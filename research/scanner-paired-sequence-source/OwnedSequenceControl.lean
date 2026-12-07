import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness
def main : IO Unit := do
  for input in ["? - a\n: b\n","?\n- a\n: b\n"] do
    match scanNextToken (scanSeed input) with
    | .ok (some question) =>
      match scanNextToken question with
      | .ok (some dash) =>
        match scanNextToken dash with
        | .ok (some content) =>
          unless markedCols dash == [0] && markedCols content == [0] && dash.indents == content.indents &&
              (scan input).isOk do throw (IO.userError s!"original marked sequence control failed: {repr input}")
          IO.println s!"Original mark before/after real item: {repr input}; dash={markedCols dash}; item={markedCols content}; sequence-kind={dash.indents.back?.map (·.isSequence)}; PASS"
        | _ => throw (IO.userError "no actual sequence item")
      | _ => throw (IO.userError "no actual dash")
    | _ => throw (IO.userError "no actual question")
