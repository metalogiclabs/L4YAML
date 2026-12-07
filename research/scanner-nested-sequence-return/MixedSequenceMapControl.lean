import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Scanner.RegisterWitness
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness
def mixedInput (nested landed crlf : Bool) : String :=
  let text := if nested then
    if landed then "?\n  ?\n  - ? a\n    : b\n  - ? c\n    : d\n  : e\n: f\n"
    else "? ? - ? a\n      : b\n    - ? c\n      : d\n  : e\n: f\n"
    else if landed then "?\n- ? a\n  : b\n- ? c\n  : d\n: e\n"
    else "? - ? a\n    : b\n  - ? c\n    : d\n: e\n"
  if crlf then text.replace "\n" "\r\n" else text

def main : IO Unit := do
  let mut count : Nat := 0
  let mut questions : Nat := 0
  let mut higherMarks : Nat := 0
  let mut mappingRows : Nat := 0
  let mut rootReturns : Nat := 0
  let mut mismatches : Nat := 0
  for nested in [false,true] do
    for landed in [false,true] do
      for crlf in [false,true] do
        let text := mixedInput nested landed crlf
        unless (scan text).isOk && (parseYaml text).isOk do throw (IO.userError s!"mixed sequence-map refused:{repr text}")
        count := count+1
        let mut before := scanSeed text
        let mut rootCol : Option Nat := none
        for _ in List.range ((text.utf8ByteSize+1)*4) do
          let pending := match before.tokens.back? with
            | some token => match token.val with | .blockEntry => true | _ => false
            | none => false
          let walking := scanNextToken_preprocess before
          match scanNextToken before with
          | .error _ => throw (IO.userError "accepted mixed sequence-map next step refused")
          | .ok none => break
          | .ok (some after) =>
            match walking with
            | .ok (some (prep,ch)) =>
              if ch == '-' then
                match rootCol with
                | none => rootCol := some prep.col
                | some root => if prep.col == root then rootReturns := rootReturns+1
              if pending && ch == '?' then
                questions := questions+1
                match rootCol with
                | none => mismatches := mismatches+1
                | some root =>
                  if root < prep.col && (markedCols after).contains prep.col then higherMarks := higherMarks+1 else mismatches := mismatches+1
                  if after.indents.back?.map IndentEntry.isSequence == some false then mappingRows := mappingRows+1 else mismatches := mismatches+1
            | _ => pure ()
            before := after
  IO.println s!"Mixed sequence-map control:inputs={count};accepts={count};actual_question_pushes={questions};new_marks_above_original_sequence_root={higherMarks};new_mapping_rows={mappingRows};original_sequence_returns={rootReturns};physical_mismatches={mismatches}"
  unless mismatches == 0 do throw (IO.userError "mixed sequence-map physical control failed")
