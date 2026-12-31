import L4YAML.Proofs.Production.ScannerPlainScalarValid
import L4YAML.Parser.TokenParser
open L4YAML L4YAML.Scanner L4YAML.TokenParser

def closes (ts : Array (Positioned YamlToken)) (i : Nat) : Bool := Id.run do
  let p : ParseState := {tokens:=ts,pos:=i}
  match p.peek? with
  | some .flowSequenceStart =>
    for k in [4*(ts.size-(i+1))+6, 4*ts.size+4, 4*ts.size+12] do
      if let .ok (_,q) := parseFlowSequenceLoop p.advance k #[] then
        if q.peek? != some .flowSequenceEnd then return false
    return true
  | some .flowMappingStart =>
    for k in [4*(ts.size-(i+1))+6, 4*ts.size+4, 4*ts.size+12] do
      if let .ok (_,q) := parseFlowMappingLoop p.advance k #[] then
        if q.peek? != some .flowMappingEnd then return false
    return true
  | _ => return true

def parts : List String :=
  ["a","a:","a: b","- a","? a",": b","&x","!t","&x a","!t a","[a]","{a: b}","[a,","{a:","&x [","&x]","b]","b}","---","...","","#x","    a","a: [","k: a: z","'a\nb'","\"a\nb\"","|\n  a",">\n  x","? [a,b]","[{a: [b]}]","{[a]: {b: c}}"]
def inputs : List String :=
  (parts.flatMap fun a => parts.flatMap fun b => parts.flatMap fun c =>
    ["\n","\n  "," "].map fun sep => a++sep++b++sep++c) ++
  (parts.flatMap fun a => parts.flatMap fun b =>
    ["[" ++ a ++ ", " ++ b ++ "]","{" ++ a ++ ", " ++ b ++ "}", "[?\n" ++ a ++ ": " ++ b ++ "]","{?\n" ++ a ++ ": " ++ b ++ "}"])
def main : IO Unit := do
  let mut ok := 0
  let mut bad := 0
  let mut opens := 0
  for input in inputs do
    match scanFiltered input with
    | .ok ts =>
      ok := ok+1
      for i in List.range ts.size do
        if (ts[i]!).val == .flowSequenceStart || (ts[i]!).val == .flowMappingStart then opens := opens+1
        if !closes ts i then
          bad := bad+1
          if bad ≤ 12 then IO.println s!"REFUTED {repr input} at {i} {repr (ts.map (·.val))}"
    | _ => pure ()
  IO.println s!"inputs={inputs.length} successful={ok} opens={opens} refuted={bad}"
  if bad != 0 then throw (IO.userError "counterexample")
