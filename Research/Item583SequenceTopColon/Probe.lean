import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

open L4YAML L4YAML.Scanner

def indentWidths (s : ScannerState) : List (Int × Bool) :=
  s.indents.toList.map fun e => (e.column, e.isSequence)

def pad (n : Nat) : String := String.ofList (List.replicate n ' ')

-- Freeze malformed sequence-top colon landings, valid explicit returns,
-- valid mapping siblings and ordinary sequence controls at arbitrary sampled depth.
def controls : List (String × Bool × String) := Id.run do
  let mut out := []
  for d in List.range 5 do
    let p := String.join ((List.range d).map fun i =>
      pad (2*i) ++ "outer" ++ toString i ++ ":\n")
    let n := 2*d
    for kind in List.range 4 do
      let seq := match kind with
        | 0 => pad (n+2) ++ "- a\n"
        | 1 => pad (n+2) ++ "-\n"
        | 2 => pad (n+2) ++ "-\n" ++ pad (n+4) ++ "- a\n"
        | _ => pad (n+2) ++ "-\n" ++ pad (n+4) ++ "-\n"
      let q := p ++ pad n ++ "?\n" ++ seq
      out := (s!"bad-seq-colon-d{d}-s{kind}", false,
        q ++ pad (n+2) ++ ": b\n" ++ pad n ++ ": w\n") :: out
      out := (s!"good-value-d{d}-s{kind}", true,
        q ++ pad n ++ ": w\n") :: out
      out := (s!"bad-seq-question-d{d}-s{kind}", false,
        q ++ pad (n+2) ++ "? b\n" ++ pad n ++ ": w\n") :: out
    out := (s!"good-map-sibling-d{d}", true,
      p ++ pad n ++ "key:\n" ++ pad (n+2) ++ "- a\n" ++ pad n ++ "? sibling\n" ++ pad n ++ ": w\n") :: out
    out := (s!"good-compact-return-d{d}", true,
      p ++ pad n ++ "? - a\n" ++ pad n ++ ": w\n") :: out
  return out.reverse

def trace (name : String) (expected : Bool) (input : String) : IO (Nat × Nat × Nat × Nat) := do
  let scanned := scan input
  let scannerOK := scanned.isOk
  let parserOK := (L4YAML.TokenParser.parseYaml input).isOk
  let mut state := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed input
  let mut noPop := 0
  let mut pop := 0
  let mut rejected := 0
  let mut explicitReturn := 0
  IO.println s!"case={name};expected={expected};scan={scannerOK};parse={parserOK};input={repr input}"
  for _ in List.range ((input.utf8ByteSize+1)*4) do
    match scanNextToken_preprocess state with
    | .ok (some (prep, ch)) =>
      let active := if prep.allowDirectives then
        {prep with allowDirectives := false, documentEverStarted := true} else prep
      let cleared := scanValueClearKey active
      let topSeq := match active.indents.back? with
        | some e => e.isSequence && e.column == (active.col : Int)
        | none => false
      let generic := active.explicitKeyLine.isNone ||
        cleared.simpleKey.possible || (active.col : Int) != active.explicitKeyCol
      let hasLowerMark := active.explicitKeyLine.isSome &&
        decide (active.explicitKeyCol < (active.col : Int))
      let clearedHere := active.simpleKey.possible && !cleared.simpleKey.possible
      if ch == ':' && !active.inFlow && topSeq && generic && hasLowerMark && clearedHere then
        let disp := scanNextToken_dispatchBlockIndicators active ch
        let step := scanNextToken state
        let moved := indentWidths state != indentWidths prep
        let dispOK := match disp with | .ok (some _) => true | _ => false
        let stepOK := match step with | .ok (some _) => true | _ => false
        IO.println s!"target={name};pop={moved};dispatch={dispOK};step={stepOK};col={active.col};mark={active.explicitKeyCol};before={repr (indentWidths state)};landed={repr (indentWidths active)};offset={active.offset};line={active.line}"
        if stepOK then
          if moved then pop := pop + 1 else noPop := noPop + 1
        else rejected := rejected + 1
      if ch == ':' && !active.inFlow && !generic then
        match scanNextToken state with
        | .ok (some _) => explicitReturn := explicitReturn + 1
        | _ => pure ()
    | _ => pure ()
    match scanNextToken state with
    | .ok (some next) => state := next
    | _ => break
  return (noPop, pop, rejected, explicitReturn)

def main : IO Unit := do
  let mut noPop := 0
  let mut pop := 0
  let mut rejected := 0
  let mut explicitReturns := 0
  let mut expectedMismatch := 0
  for (name, expected, input) in controls do
    let (a,b,c,d) ← trace name expected input
    noPop := noPop + a
    pop := pop + b
    rejected := rejected + c
    explicitReturns := explicitReturns + d
    if (L4YAML.TokenParser.parseYaml input).isOk != expected then
      expectedMismatch := expectedMismatch + 1
  IO.println s!"summary;cases={controls.length};acceptedNoPop={noPop};acceptedPop={pop};rejectedTargets={rejected};explicitReturns={explicitReturns};parserExpectationMismatch={expectedMismatch}"
