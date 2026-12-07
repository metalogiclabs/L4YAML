import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Scanner.RegisterWitness
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness

def implicitMixedInput (nested landed crlf : Bool) (key : String) : String :=
  let text := if nested then
    if landed then s!"?\n  ?\n  - {key}: b\n  - {key}: d\n  : e\n: f\n"
    else s!"? ? - {key}: b\n    - {key}: d\n  : e\n: f\n"
    else if landed then s!"?\n- {key}: b\n- {key}: d\n: e\n"
    else s!"? - {key}: b\n  - {key}: d\n: e\n"
  if crlf then text.replace "\n" "\r\n" else text

def main : IO Unit := do
  let mut count : Nat := 0
  let mut maps : Nat := 0
  let mut keyRows : Nat := 0
  let mut rightColons : Nat := 0
  let mut widerSlots : Nat := 0
  let mut preserved : Nat := 0
  let mut rootReturns : Nat := 0
  let mut mismatches : Nat := 0
  for nested in [false,true] do
    for landed in [false,true] do
      for crlf in [false,true] do
        for key in ["a","\"a\"","[a]"] do
          let text := implicitMixedInput nested landed crlf key
          unless (scan text).isOk && (parseYaml text).isOk do throw (IO.userError s!"implicit mixed input refused:{repr text}")
          count := count+1
          let mut before := scanSeed text
          let mut rootCol : Option Nat := none
          for _ in List.range ((text.utf8ByteSize+1)*4) do
            let walking := scanNextToken_preprocess before
            match scanNextToken before with
            | .error _ => throw (IO.userError "accepted implicit-map next step refused")
            | .ok none => break
            | .ok (some after) =>
              match walking with
              | .ok (some (prep,ch)) =>
                if ch == '-' then
                  match rootCol with
                  | none => rootCol := some prep.col
                  | some root => if prep.col == root then rootReturns := rootReturns+1
                if ch == ':' && prep.simpleKey.possible && prep.currentIndent < (prep.simpleKey.pos.col:Int) then
                  maps := maps+1
                  if after.indents.size == prep.indents.size+1 &&
                      after.indents.back?.map IndentEntry.column == some (prep.simpleKey.pos.col:Int) &&
                      after.indents.back?.map IndentEntry.isSequence == some false then keyRows := keyRows+1 else mismatches := mismatches+1
                  if prep.simpleKey.pos.col < prep.col then rightColons := rightColons+1 else mismatches := mismatches+1
                  if prep.simpleKey.pos.col+1 < after.col then widerSlots := widerSlots+1 else mismatches := mismatches+1
                  if markedCols after == markedCols prep then preserved := preserved+1 else mismatches := mismatches+1
              | _ => pure ()
              before := after
  IO.println s!"Implicit sequence-map control:inputs={count};accepts={count};actual_implicit_map_pushes={maps};saved_key_rows={keyRows};colons_right_of_key={rightColons};value_slots_beyond_row_plus_one={widerSlots};original_marks_preserved={preserved};original_sequence_returns={rootReturns};physical_mismatches={mismatches}"
  unless count == 24 && maps == 48 && rootReturns == 24 && mismatches == 0 do throw (IO.userError "implicit sequence-map physical control failed")
