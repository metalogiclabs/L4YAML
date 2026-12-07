import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace QuestionGeometryControl
def separators := [" ","  ","        ","\n  ","\r\n  "," # c\n  ","\n\n    "," \n # c\n    ","\t"," \t ","\n\t  ","\n \t "]
def inspect (input : String) : Nat × Bool × Bool :=
  match scanNextToken (scanSeed input) with
  | .ok (some root) =>
    match scanNextToken_preprocess root,scanNextToken root with
    | .ok (some (prep,'?')),.ok (some child) =>
      let active := if prep.allowDirectives then
        {prep with allowDirectives := false,documentEverStarted := true} else prep
      match scanNextToken_dispatchBlockIndicators active '?' with
      | .ok (some _) => (if root.currentIndent < (prep.col : Int) then 2 else 1,
          !prep.hasTabInPrecedingWhitespace &&
          (!(root.currentIndent < (prep.col : Int)) || child.indents.size == root.indents.size+1),
          prep.line > root.line)
      | _ => (0,true,false)
    | _,_ => (0,true,false)
  | _ => (0,true,false)
end QuestionGeometryControl
def main : IO Unit := do
  let mut reached := 0
  let mut landed := 0
  let mut refused := 0
  let mut nonpush := 0
  let mut accepted := 0
  for indent in ["","  ","     "] do
    for sep in QuestionGeometryControl.separators do
      let input := indent ++ "?" ++ sep ++ "? [a]\n" ++ indent ++ "  : b\n" ++ indent ++ ": c\n"
      let (live,valid,broke) := QuestionGeometryControl.inspect input
      unless valid do throw (IO.userError s!"question opening geometry refuted: {repr input}")
      if live == 2 then
        reached := reached+1
        if broke then landed := landed+1
      else if live == 1 then nonpush := nonpush+1
      else refused := refused+1
      if (scan input).isOk then accepted := accepted+1
  unless reached > 0 && landed > 0 && refused > 0 && accepted > 0 do
    throw (IO.userError "geometry control vacuous")
  IO.println s!"Actual question geometry: inputs=36; reached={reached}; landed={landed}; nonpush={nonpush}; refused={refused}; full_accepts={accepted}; refutations=0"
