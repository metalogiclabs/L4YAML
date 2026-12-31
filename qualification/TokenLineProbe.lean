import L4YAML.Proofs.Production.ScannerPlainScalarValid
open L4YAML L4YAML.Scanner

def pieces : List String :=
  ["a","a:","a: b","- a","? a",": b","&x","!t","&x a","!t a","[a]","{a: b}","[a,","{a:","&x [","&x]","b]","b}","---","...","","#x","    a","a: [","k: a: z","'a\nb'","\"a\nb\"","|\n  a",">\n  x","? [a,b]","[{a: [b]}]","{[a]: {b: c}}"]
def inputs : List String :=
  pieces.flatMap fun a => pieces.flatMap fun b => pieces.flatMap fun c =>
    ["\n","\n  "," "].map fun sep => a++sep++b++sep++c
def ordered (ts : Array (Positioned YamlToken)) : Bool :=
  (List.range ts.size).all fun j => if j=0 then true else (ts[j-1]!).pos.line ≤ (ts[j]!).pos.line
def main : IO Unit := do
  let mut ok := 0
  let mut bad := 0
  for input in inputs do
    match scan input with
    | .ok ts =>
      ok := ok+1
      if !ordered ts then
        bad := bad+1
        if bad ≤ 10 then IO.println s!"REFUTED {repr input} {repr (ts.map fun t => (t.val,t.pos.line))}"
    | _ => pure ()
  IO.println s!"inputs={inputs.length} successful={ok} unordered={bad}"
  if bad != 0 then throw (IO.userError "counterexample")
