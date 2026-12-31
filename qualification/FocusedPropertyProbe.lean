import DocumentProgress
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.EntrySiteClosure
open L4YAML.Proofs.ScannerPlainScalarValid

def probeBoundary (ps : ParseState) (st : StreamState) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | k+1 =>
    if st == .afterDocument && !L4YAML.Proofs.StreamShape.isBoundary ps.peek? then false else
    match ps.peek? with
    | none | some .streamEnd => true
    | some .documentEnd => probeBoundary ps.advance .afterDocumentEnd k
    | some t =>
      if !st.validNextToken t then true else
      match parseDocument ps with
      | .error _ => true
      | .ok (_,q) =>
        let (b,q') := (Reset q).tryConsume .documentEnd
        if q'.pos == ps.pos then true else
          probeBoundary q' (if b then .afterDocumentEnd else .afterDocument) k

def probeKey (ts : Toks) (i fuel : Nat) (prefixOnly : Bool := false) : Bool := Id.run do
  let p : ParseState := ({tokens := ts, pos := i} : ParseState).declareAnchor "x"
  if p.peek? != some .key then return true
  let r := if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)
  match r with
  | .error _ => return true
  | .ok (_,q) =>
    if q.peek? != some .value then return true
    let kp := p.peekPos?.getD {offset:=0,line:=0,col:=0}
    let v := q.advance
    for j in [v.pos:min (v.pos+2) ts.size] do
      let t := ts[j]!
      if prefixOnly && !t.val.isNodeProperty then break
      if t.val.isNodeProperty && t.pos.line != valueLine v && t.pos.col <= kp.col then
        return false
    if keyHas p && (v.peek? == some .blockSequenceStart || v.peek? == some .blockMappingStart) &&
      (v.peekPos?.getD {offset:=0,line:=0,col:=0}).line == kp.line then return false
    return true

def candidates : List String :=
  let keys := ["a:", "? a\n:", "?\n a\n:", "a: \n b:", "- a:", "outer:\n a:", "? [a]\n:"]
  let props := ["&x", "!t", "&y", "!s", "&x !t", "!t &x", "&x &y", "!t !s"]
  let body := ["", "a", "a: b", "- a", "? a", ":", "[a]", "{a: b}", "[a]: b", "{a: b}: c", "[a, {b: c}]", "{a: [b]}", "|\n  b", ">\n  b", "*x", "'a'", "\"a\"", "...", "---", "a: [", "[a, b]", "[a]:", "[a]\n:", "#x", "? a\n: b"]
  let ender := ["", "\nnext: z", " : z", "\n..."]
  keys.flatMap fun k => props.flatMap fun p => props.flatMap fun p2 =>
    ["\n","\n ","\n  "," "].flatMap fun sep =>
      [" ", "\n"].flatMap fun sep2 =>
        body.flatMap fun b =>
          [" ", "\n", "\n "].flatMap fun sep3 =>
            ender.map fun e => k ++ sep ++ p ++ sep2 ++ p2 ++ sep3 ++ b ++ e

def main : IO Unit := do
  let mut scanned := 0
  let mut failures := 0
  let mut first := ""
  for s in candidates do
    match scanFiltered s with
    | .error _ => pure ()
    | .ok ts =>
      scanned := scanned+1
      if !(List.range ts.size).all (fun i => flowNesting ts i != 0 || probeKey ts i (4*ts.size+4) true) then
        failures := failures+1
        if first == "" then first := s
        if failures ≤ 10 then IO.println s!"PROPERTY/KEY REFUTER {repr s}"
  IO.println s!"inputs={candidates.length} scanned={scanned} failures={failures} first={repr first}"
  if failures != 0 then throw (IO.userError "remaining premise refuted")
