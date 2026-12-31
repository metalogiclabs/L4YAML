import RootBlockBalanceReduction
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ScannerPlainScalarValid

def roots : Array String := #["a: b", "a:", "a: &a", "- a", "-", "- &a", "? a", "? a\n: b", "?", ":", ": a",
  "?\n- a\n: b", "a:\n - b", "a:\n b: c", "a:\n- b", "a:\n- &a", "- a:\n  b: c",
  "? [a]\n: b", "? a\n: [b]", "a:\n  b:\n  - c", "a: []", "a: {}", "a:\n b: &a", "a:\n b: !t",
  "-\n  -", "-\n  x: y", "?\n  x: y\n: z", "-\n  |\n    c", "a: >\n  b"]
def units : Array String := #["a", "b", "a: b", "a:", "- a", "-", "? a", "?", ": b", ":", "&a", "&z", "!t",
  "&z !t", "&z [c]", "*a", "[a]", "{a: b}", "\"a\"", "'a'", "|\n  a", "# c", "---", "...", "a: &z", "- &z",
  "?\n a", "%YAML 1.2", "b: []", "-\n  -", "?\n  a: b", "[a, b]", "a: *a", "a:\n  - b"]
def whitespace : Array String := #[" ", "\n", "\n ", "\n  ", "\n   ", "\n    ", "\n\t", "\n# c\n", "\n\n"]
def pick (a : Array String) (n : Nat) : String := a[n % a.size]!
def check (ts : Array (Positioned YamlToken)) : Option (Nat × Nat × Int) := Id.run do
  for i in [:ts.size] do
    if df ts 0 i == 0 && flowNesting ts i == 0 then
      let p : ParseState := {tokens:=ts,pos:=i}
      let p := (p.declareAnchorOpt (some "a")).declareAnchorOpt (some "z")
      let h := match p.peek? with
        | some .blockSequenceStart => parseBlockSequence p (4*ts.size+3)
        | some .blockMappingStart => parseBlockMapping p (4*ts.size+3)
        | _ => .error (.fuelExhausted 0 0)
      match h with
      | .ok (_,q) =>
        let n := df ts 0 q.pos
        if n != 0 then return some (i,q.pos,n)
      | .error _ => pure ()
  return none

def main : IO Unit := do
  let mut seed := 314159
  let mut scanned := 0
  let mut bad := 0
  for _ in [:250000] do
    seed := (1664525*seed + 1013904223) % (2^32)
    let r := pick roots seed
    seed := (1664525*seed + 1013904223) % (2^32)
    let n := 2 + seed%5
    let mut s := r
    for _ in [:n] do
      seed := (1664525*seed + 1013904223) % (2^32)
      s := s ++ pick whitespace seed
      seed := (1664525*seed + 1013904223) % (2^32)
      s := s ++ pick units seed
    match scanFiltered s with
    | .error _ => pure ()
    | .ok ts =>
      scanned := scanned+1
      if let some (i,q,n) := check ts then
        bad := bad+1
        if bad ≤ 20 then IO.println s!"REFUTER {repr s} {i}→{q} depth={n} TOKENS {repr (ts.map (·.val))}"
  IO.println s!"inputs=250000 scanned={scanned} refuters={bad}"
