import L4YAML.Proofs.Production.ScannerPlainScalarValid
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
def scanSeed (input : String) : ScannerState :=
  let s := (ScannerState.mk' input).emit .streamStart
  match s.peek? with | some '\uFEFF' => s.consumeBOM | _ => s

def zeroKeys (s : ScannerState) : Bool :=
  (s.flowLevel != 0 || !s.simpleKey.possible || flowNesting s.tokens s.simpleKey.tokenIndex == 0) &&
  (s.simpleKeyStack.size == 0 || !(s.simpleKeyStack[0]!).possible ||
     flowNesting s.tokens (s.simpleKeyStack[0]!).tokenIndex == 0)
def zeroBlocks (s : ScannerState) : Bool :=
  (List.range s.tokens.size).all fun j =>
    (s.tokens[j]!).val != .blockMappingStart || flowNesting s.tokens j == 0

def inspect (s : ScannerState) (fuel : Nat) : Nat × Nat × Nat × Nat :=
  let k := (if zeroKeys s then 0 else 1) + (match scanNextToken_preprocess s with | .ok (some (p,_)) => if zeroKeys p then 0 else 1 | _ => 0)
  let b := (if zeroBlocks s then 0 else 1) + (match scanNextToken_preprocess s with | .ok (some (p,_)) => if zeroBlocks p then 0 else 1 | _ => 0)
  let informative := if s.flowLevel != 0 && s.simpleKeyStack.size > 0 && (s.simpleKeyStack[0]!).possible then 1 else 0
  match fuel with
  | 0 => (1,k,b,informative)
  | n+1 =>
    match scanNextToken s with
    | .ok (some q) =>
      let (x,y,z,w) := inspect q n
      (x+1,y+k,z+b,w+informative)
    | _ => (1,k,b,informative)

def candidates : List String :=
  let parts := ["a", "a:", "a: b", "a: &x", "a: !t", "- a", "- &x", "- !t", "?", "? a", "? &x", ": b", "&x", "!t", "&x a", "!t a", "[a]", "{a: b}", "[a,", "{a:", "&x [", "&x]", "b]", "b}", "---", "...", "", "#x","    a", "a: [", "k: a: z", "[{a: [b]}]", "? [a,b]", "[[a], [b]]", "{[a]: {b: c}}"]
  (parts.flatMap fun p => parts.flatMap fun q =>
    ["\n", "\n ", "\n  ", " ", "\n    "].map fun sep => p ++ sep ++ q) ++
  (parts.flatMap fun p => parts.flatMap fun q => ["\n", "\n  "].flatMap fun sep =>
    ["\n---", "\nb", "\n&x c", "\n!t [b]", "\n- d", "\n: c", "\n  b:", "]", "}", ": v"].map fun r => p++sep++q++r)
def main : IO Unit := do
  let mut states := 0
  let mut keyBad := 0
  let mut blockBad := 0
  let mut informative := 0
  for input in candidates do
    let (n,k,b,w) := inspect (scanSeed input) (4 * (input.utf8ByteSize + 1))
    states := states+n
    keyBad := keyBad+k
    blockBad := blockBad+b
    informative := informative+w
    if k+b > 0 && keyBad + blockBad ≤ 20 then IO.println s!"REFUTE {repr input} {k}/{b}"
  IO.println s!"inputs={candidates.length} states={states} keyBad={keyBad} blockBad={blockBad} stacked={informative}"
  if keyBad + blockBad != 0 then throw (IO.userError "counterexample")
