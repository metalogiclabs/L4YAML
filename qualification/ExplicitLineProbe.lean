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
  let parts := ["a", "a:", "a: b", "a: &x", "a: !t", "- a", "- &x", "- !t", "?", "? a", "? &x", ": b", "&x", "!t", "&x a", "!t a", "[a]", "{a: b}", "[a,", "{a:", "&x [", "&x]", "b]", "b}", "---", "...", "", "#x","    a", "a: [", "k: a: z", "*x", "&x [*x]", "? *x", ": *x"]
  parts.flatMap fun p => parts.flatMap fun q => parts.flatMap fun r =>
    ["\n", "\n ", "\n  ", " "].flatMap fun sep => ["\n", "\n  ", " "].map fun sep2 =>
      p ++ sep ++ q ++ sep2 ++ r

def main : IO Unit := do
  let mut scanned := 0
  let mut sites := 0
  let mut bad := 0
  let mut first := ""
  for s in candidates do
    if let .ok ts := scanFiltered s then
      scanned := scanned+1
      for i in List.range ts.size do
        let t := ts[i]!
        let next := ts[i+1]!
        if t.val == .value && flowNesting ts i == 0 &&
           (next.val == .blockSequenceStart || next.val == .blockMappingStart) &&
           next.pos.line == t.pos.line then
          sites := sites+1
          if (List.range i).any (fun j => ts[j]!.val == .key && flowNesting ts j == 0 && ts[j]!.pos.line == t.pos.line) then
            bad := bad+1
            if first == "" then first := s!"{repr s} {repr (ts.map fun t => (t.val,t.pos.line,t.pos.col))}"
            if bad <= 8 then IO.println s!"REFUTER {first}"
  IO.println s!"inputs={candidates.length} scanned={scanned} sameLineBlockValues={sites} earlierSameLineKeys={bad} first={repr first}"
