import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
namespace SameRowControl
def inspect (input : String) : Option Bool :=
  match scanNextToken (scanSeed input) with
  | .ok (some before) =>
    match scanNextToken_preprocess before,scanNextToken before with
    | .ok (some (prep,'?')),.ok (some after) =>
      if before.currentIndent == (prep.col : Int) then
        some (before.indents == prep.indents && after.indents == before.indents &&
          prep.line > before.line && !prep.hasTabInPrecedingWhitespace &&
          goOut before.tokens.toList [] == goOut after.tokens.toList [])
      else none
    | _,_ => none
  | _ => none
end SameRowControl
def main : IO Unit := do
  let mut reached := 0
  let mut other := 0
  let mut accepted := 0
  for indent in [""," ","  ","     "] do
    for gap in ["\n","\r\n"," # c\n","\n\n"," # c\n # d\n"," ","\t"] do
      let input := indent ++ "?" ++ gap ++ indent ++ "? []\n" ++ indent ++ ": a\n"
      match SameRowControl.inspect input with
      | some true => reached := reached+1
      | some false => throw (IO.userError s!"same-row question/history refuted: {repr input}")
      | none => other := other+1
      if (scan input).isOk then accepted := accepted+1
  unless reached > 0 && other > 0 && accepted > 0 do throw (IO.userError "same-row control vacuous")
  IO.println s!"Same-row questions: inputs=28; reached={reached}; other_or_refused={other}; full_accepts={accepted}; history/row refutations=0"
