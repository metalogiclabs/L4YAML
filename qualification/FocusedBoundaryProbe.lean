import DocumentProgress
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Tests.Guards.TrailingFrontier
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

def roots : List String := ["a: b", "a:", "a: &x", "- a", "-", "- &x", "? a", "? a\n: b", "?", ":", ": a", "?\n- a\n: b", "a:\n - b", "a:\n b: c", "&x", "!t", "&x !t", "&x [b]", "[b]", "{b: c}", "\"q\"", "'q'", "|\n  x", "a: |\n  x", "- |\n  x", "---", "--- a", "---\n a: b", "&x\n a: b", "? &x\n: b", "a:\n- b", "a:\n- &x", "- a:\n  b: c", "? [a]\n: b", "? a\n: [b]", "a:\n  b:\n  - c"]

def landings : List String := ["a", "a: b", "a:", "- a", "-", "? a", "?", ": b", ":", "&x", "&y", "!t", "&y !t", "&y [c]", "*x", "[a]", "{a: b}", "\"a\"", "'a'", "|\n  a", "# c", "---", "...", "a: &y", "- &y", "?\n a", "%YAML 1.2"]

def indent (s : String) (n : Nat) : String :=
  String.intercalate "\n" ((s.splitOn "\n").map fun x => String.ofList (List.replicate n ' ') ++ x)

def main : IO Unit := do
  let mut count := 0
  let mut scanned := 0
  let mut bad := 0
  for root in roots do
    for n in [0,1,2,4] do
      for landing in landings do
        for sep in [" ", "\n", "\n ", "\n  ", "\n    ", "\n\t", "\n# c\n", "\n\n"] do
          for tail in ["", "\n...", "\n---", " : c", "\na: d", "\n- e", "\n&y", "\n!s", "\n  b: c", "\n  [c]"] do
            let s := indent root n ++ sep ++ landing ++ tail
            count := count+1
            match scanFiltered s with
            | .error _ => pure ()
            | .ok ts =>
              scanned := scanned+1
              if !probeBoundary {tokens:=ts,pos:=1} .initial ts.size then
                bad := bad+1
                if bad ≤ 15 then IO.println s!"REFUTER {repr s} TOKENS {repr (ts.map (·.val))}"
  IO.println s!"inputs={count} scanned={scanned} boundaryRefuters={bad}"
