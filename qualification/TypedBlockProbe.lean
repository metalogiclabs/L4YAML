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

def typed (ts : Array (Positioned YamlToken)) : Option (Nat × String) := Id.run do
  let mut stack : List Nat := []
  for i in List.range ts.size do
    let t := ts[i]!.val
    match t with
    | .blockSequenceStart => stack := 0 :: stack
    | .blockMappingStart => stack := 1 :: stack
    | .flowSequenceStart => stack := 2 :: stack
    | .flowMappingStart => stack := 3 :: stack
    | .blockEnd => match stack with
      | 0 :: rest | 1 :: rest => stack := rest
      | _ => return some (i, "blockEnd")
    | .flowSequenceEnd => match stack with
      | 2 :: rest => stack := rest
      | _ => return some (i, "seqEnd")
    | .flowMappingEnd => match stack with
      | 3 :: rest => stack := rest
      | _ => return some (i, "mapEnd")
    | .blockEntry => match stack with
      | 0 :: _ | 1 :: _ => pure ()
      | _ => return some (i, "blockEntry")
    | .key | .value => match stack with
      | 1 :: _ | 2 :: _ | 3 :: _ => pure ()
      | _ => return some (i, if t == .key then "key" else "value")
    | .flowEntry => match stack with
      | 2 :: _ | 3 :: _ => pure ()
      | _ => return some (i, "flowEntry")
    | .streamEnd | .documentStart | .documentEnd | .versionDirective .. | .tagDirective .. =>
      if !stack.isEmpty then return some (i, "boundary")
    | _ => pure ()
  if !stack.isEmpty then return some (ts.size, "unclosed")
  return none

def main : IO Unit := do
  let mut scanned := 0
  let mut bad := 0
  let mut first := ""
  for s in candidates do
    if let .ok ts := scanFiltered s then
      scanned := scanned+1
      if let some (i,reason) := typed ts then
        bad := bad+1
        if first == "" then first := s!"{repr s} {i} {reason}"
        if bad <= 8 then IO.println s!"REFUTER {repr s} {i} {reason} {repr (ts.map (·.val))}"
  IO.println s!"inputs={candidates.length} scanned={scanned} typedRefuters={bad} first={repr first}"
