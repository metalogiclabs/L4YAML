import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
namespace PairedSourceControl
def inputs : List String :=
  ["", "x", "?x", "---\n? [x]\n: y", "%TAG !e! tag:example.com,2026:\n---\n? [x]\n: y"] ++
  (["", "\uFEFF", "# c\n", "\uFEFF# c\r\n", "\n\n", "  # c\n"].flatMap fun leading =>
   ["", " ", "  ", "     "].flatMap fun indentation =>
   ["", "[]\n: x", "{a: b}\n: c", "&x [a,*x]\n: y", "? [x]\n  : y\n: z"].map fun body =>
     leading ++ indentation ++ "? " ++ body)
def firstQuestion (input : String) : Option Bool :=
  let seed := scanSeed input
  match scanNextToken_preprocess seed,scanNextToken seed with
  | .ok (some (prep,'?')),.ok (some after) =>
    let active := if prep.allowDirectives then
      {prep with allowDirectives := false,documentEverStarted := true} else prep
    match scanNextToken_dispatchBlockIndicators active '?' with
    | .ok (some actual) => some (actual.tokens == after.tokens && actual.offset == after.offset &&
        actual.indents == after.indents && after.indents.size == 2 &&
        after.indents[0]!.column == -1 && after.indents[1]!.column == (prep.col : Int) &&
        !after.indents[1]!.isSequence && after.currentIndent == (prep.col : Int) &&
        (goOut after.tokens.toList []).1.isEmpty && (goOut after.tokens.toList []).2.isEmpty)
    | _ => none
  | _,_ => none
def seedEmpty (input : String) : Bool :=
  let state := scanSeed input
  state.indents.size == 1 && state.indents[0]!.column == -1 &&
    !(scanLoop state 0).isOk
end PairedSourceControl
def main : IO Unit := do
  let mut reached := 0
  let mut blocked := 0
  for input in PairedSourceControl.inputs do
    unless PairedSourceControl.seedEmpty input do throw (IO.userError "seed family/fuel-zero control failed")
    match PairedSourceControl.firstQuestion input with
    | some true => reached := reached+1
    | some false => throw (IO.userError s!"root source alignment refuted: {repr input}")
    | none => blocked := blocked+1
  IO.println s!"Paired-map-source control: seed/fuel0={PairedSourceControl.inputs.length}; root questions={reached}; failed hypotheses={blocked}; refutations=0"
