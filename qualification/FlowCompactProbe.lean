import L4YAML.Proofs.Production.ScannerPlainScalarValid
import L4YAML.Parser.TokenParser
open L4YAML L4YAML.Scanner L4YAML.TokenParser

def symbols : List String := ["x", " ", "\n", ":", "?", ",", "&x", "!t", "'x'", "[x]", "{x: y}"]
def words : Nat → List String
  | 0 => [""]
  | n+1 => (words n).flatMap (fun p => symbols.map (p ++ ·))

def checkLoops (ts : Array (Positioned YamlToken)) (i : Nat) : Nat × Nat := Id.run do
  let p : ParseState := {tokens := ts,pos := i}
  let fuel := 4*(ts.size-(i+1))+6
  match p.peek? with
  | some .flowSequenceStart =>
    match parseFlowSequenceLoop p.advance fuel #[] with
    | .ok (_,q) => return (1, if q.peek? == some .flowSequenceEnd then 0 else 1)
    | _ => return (0,0)
  | some .flowMappingStart =>
    match parseFlowMappingLoop p.advance fuel #[] with
    | .ok (_,q) => return (1, if q.peek? == some .flowMappingEnd then 0 else 1)
    | _ => return (0,0)
  | _ => return (0,0)

def main : IO Unit := do
  let mut success := 0
  let mut scanned := 0
  let mut returns := 0
  let mut bad := 0
  let mut firstBad := ""
  for n in List.range 6 do
    for w in words n do
      for s in ["["++w++"]", "{"++w++"}"] do
        scanned := scanned+1
        if let .ok ts := scanFiltered s then
          success := success+1
          for i in List.range ts.size do
            let (a,b) := checkLoops ts i
            returns := returns+a
            bad := bad+b
            if b>0 && firstBad == "" then firstBad := s
            if b>0 && bad ≤ 12 then IO.println s!"REFUTER {repr s} at {i}, tokens={repr (ts.map (·.val))}"
  IO.println s!"inputs={scanned} scanned={success} successfulLoopReturns={returns} closeRefuters={bad} firstBad={repr firstBad}"
  if bad > 0 then throw (IO.userError "AnyCloser refuted")
