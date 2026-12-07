import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace PairedSequenceControl
def observations (input : String) : Option (Bool × Bool × Bool) :=
  match scanNextToken (scanSeed input) with
  | .ok (some question) =>
    match scanNextToken_preprocess question,scanNextToken question with
    | .ok (some (prep,'-')),.ok (some after) =>
      if question.currentIndent ≤ (prep.col : Int) then
        let column := after.indents.back?.map (·.column)
        some (column == some (prep.col : Int) && !prep.hasTabInPrecedingWhitespace,
          after.indents.back?.map (·.isSequence) == some false,prep.line > question.line)
      else none
    | _,_ => none
  | _ => none
end PairedSequenceControl
def main : IO Unit := do
  let mut reached := 0
  let mut mappingRows := 0
  let mut landed := 0
  let mut other := 0
  let mut accepted := 0
  for indent in ["","  ","     "] do
    for gap in [" ","  ","\n" ++ indent," # c\n" ++ indent,"\r\n" ++ indent,
        "\n" ++ indent ++ "  ","\t"," \t ","\n\t"] do
      for item in ["a","[a]","{a: b}"] do
        let input := indent ++ "?" ++ gap ++ "- " ++ item ++ "\n" ++ indent ++ ": b\n"
        match PairedSequenceControl.observations input with
        | some (valid,mapping,broke) =>
          unless valid do throw (IO.userError s!"paired sequence row/geometry refuted: {repr input}")
          reached := reached+1
          if mapping then mappingRows := mappingRows+1
          if broke then landed := landed+1
        | none => other := other+1
        if (scan input).isOk then accepted := accepted+1
  unless reached > 0 && mappingRows > 0 && landed > 0 && other > 0 && accepted > 0 do
    throw (IO.userError "paired sequence control vacuous")
  IO.println s!"Paired sequence control: inputs=81; reached={reached}; mapping-kind sequence roles={mappingRows}; landed={landed}; other/refused={other}; full_accepts={accepted}; refutations=0"
