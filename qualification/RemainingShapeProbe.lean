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
  let mut keySites := 0
  let mut kexact := 0
  let mut badOpen := 0
  let mut openings := 0
  let mut wrongFirst := 0
  let mut db := 0
  for s in candidates do
    match scanFiltered s with
    | .error _ => pure ()
    | .ok ts =>
      scanned := scanned + 1
      if !(probeBoundary {tokens:=ts,pos:=1} .initial ts.size) then
        db := db + 1
        if db ≤ 12 then IO.println s!"BOUNDARY {repr s} {repr (ts.map (·.val))}"
      if !(List.range ts.size).all (fun i => flowNesting ts i != 0 || ([1,2,3,4,5,6,7,8,4*ts.size+4].all fun f => probeKey ts i f true)) then
        kexact := kexact + 1
        if kexact ≤ 12 then IO.println s!"EXACT PREFIX KEY {repr s}"
      if !(List.range ts.size).all (fun i => (ts[i]!).val != .blockMappingStart || flowNesting ts i == 0) then
        badOpen := badOpen + 1
        if badOpen ≤ 12 then IO.println s!"BLOCK OPEN {repr s}"
      for i in List.range ts.size do
        let t := ts[i]!.val
        if t == .blockSequenceStart || t == .blockMappingStart then
          openings := openings+1
          let next := ts[i+1]?.map (·.val)
          if !(if t == .blockSequenceStart then next == some .blockEntry else next == some .key || next == some .value) then
            wrongFirst := wrongFirst+1
      keySites := keySites + (List.range ts.size).countP (fun i => flowNesting ts i == 0 && ts[i]!.val == .key)
  IO.println s!"inputs={candidates.length} scanned={scanned} actualTopKeySites={keySites} prefixKeyFailed={kexact} blockOpenFailed={badOpen} boundaryFailed={db} blockOpenings={openings} wrongFirst={wrongFirst}"
  if kexact + badOpen + db + wrongFirst != 0 then throw (IO.userError "exact remaining premise refuted")
