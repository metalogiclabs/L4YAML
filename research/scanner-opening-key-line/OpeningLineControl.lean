import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
namespace OpeningLineControl
def prefixes : List String := ["", "a: ", "? ", "&x ", "!t ", "&x\n", "!t\n", "? &x\n", "a: &x\n ", "k:\n", "? a\n", "a: b\n", "---\n", "?\n ", "- ", "- &x\n  ", "'a\n b' ", "\"a\n b\" ", "a: 'a\n b' ", "? 'a\n b' ", "? \"a\n b\" ", "a: b\n c ", "? a\n b ", "&a\r\n ", "!t &a\n ", "? &a !t\n  "]
def bodies : List String := ["[]", "{}", "[a]", "{a: b}", "[a,\n b]", "{a:\n b}", "[&x a,*x]", "[\"a\nb\"]", "[[a],{b: [c,d]}]", "[é,λ]"]
def suffixes : List String := ["", ": c", "\n: c", "\r\n: c", "\n  : c", " #comment\n: c"]
def observations : Nat → ScannerState → List (Bool × Bool)
  | 0, _ => []
  | n+1, sc => match scanNextToken sc with
    | .ok (some next) =>
      let row := if sc.flowLevel == 0 && next.flowLevel > 0 then
        match scanNextToken_preprocess sc with
        | .ok (some (prep,_)) => [(prep.simpleKey.possible,
            !prep.simpleKey.possible || prep.simpleKey.pos.line == prep.line)]
        | _ => [(false,false)]
        else []
      row ++ observations n next
    | _ => []
-- A successful opening alone does not certify a saved position's origin.
-- This state is intentionally not claimed seed-reachable.
def forged : ScannerState :=
  let seed := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed "[]: c"
  let badPosition : YamlPos := {offset := 0,line := 7,col := 0}
  let ph : Positioned YamlToken := ⟨badPosition,.placeholder,badPosition⟩
  { seed with
    simpleKeyAllowed := false
    tokens := (seed.tokens.push ph).push ph
    simpleKey := {possible := true,tokenIndex := seed.tokens.size,pos := badPosition,endLine := 7} }
def forgedRefutes : Bool :=
  match scanNextToken_preprocess forged,scanNextToken forged with
  | .ok (some (prep,'[')),.ok (some next) => next.flowLevel > 0 &&
      prep.simpleKey.possible && prep.simpleKey.pos.line != prep.line
  | _,_ => false
end OpeningLineControl
def main : IO Unit := do
  let mut cases := 0
  let mut openings := 0
  let mut live := 0
  let mut wrong := 0
  for leading in OpeningLineControl.prefixes do
    for body in OpeningLineControl.bodies do
      for suffix in OpeningLineControl.suffixes do
        let input := leading ++ body ++ suffix
        let rows := OpeningLineControl.observations ((input.utf8ByteSize+1)*4)
          (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed input)
        cases := cases+1
        openings := openings+rows.length
        live := live+(rows.filter Prod.fst).length
        if !rows.all Prod.snd then
          wrong := wrong+1
          IO.println s!"REFUTED live-key opening line: {repr input}; full accepted={(scan input).isOk}"
  IO.println s!"Opening-line operational control: inputs={cases}; openings={openings}; live={live}; refutations={wrong}"
  if wrong > 0 then throw (IO.userError "opening live-key line hypothesis refuted")
  IO.println s!"Opening step alone (forged nonreachable key origin) REFUTED={OpeningLineControl.forgedRefutes}"
  unless OpeningLineControl.forgedRefutes do throw (IO.userError "forged-origin negative control failed")
