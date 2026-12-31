import ActualContentBalance
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.ActualBalanceComposition
open L4YAML.Tests.Guards.BlockOwnerSpan
open L4YAML.Proofs.Serialization.ParseCheckFrom

def roots : Array String := #["", "a: b", "a:", "a: &a []", "- &a x", "- a", "-", "- &a", "? a", "? a\n: b", "?", ":", ": a", "?\n- a\n: b", "a:\n - b", "a:\n b: c", "a:\n- b", "a:\n- &a", "- a:\n  b: c", "? [a]\n: b", "? a\n: [b]", "a:\n  b:\n  - c", "a: []", "a: {}", "a:\n b: &a", "a:\n b: !t", "-\n  -", "-\n  x: y", "?\n  x: y\n: z", "-\n  |\n    c", "a: >\n  b", "a: &a []\nb:", "- &a []\n-", "a: &a []\n?", "a: &a []\n:"]
def units : Array String := #["a", "b", "a: b", "a:", "- a", "-", "? a", "?", ": b", ":", "&a", "&z", "!t", "&z !t", "&z [c]", "*a", "*a :", "*a : b", "[a]", "{a: b}", "\"a\"", "'a'", "|\n  a", "# c", "---", "...", "a: &z", "- &z", "?\n a", "%YAML 1.2", "b: []", "-\n  -", "?\n  a: b", "[a, b]", "a: *a", "a:\n  - b"]
def whitespace : Array String := #[" ", "\n", "\n ", "\n  ", "\n   ", "\n    ", "\n\t", "\n# c\n", "\n\n"]
def pick (a : Array String) (n : Nat) : String := a[n % a.size]!
def wanted (t : YamlToken) := t == .blockEntry || t == .key || t == .value

def delimiter (t : Option YamlToken) := t == some .blockEnd || t == some .key || t == some .value || t == some .blockEntry || t == some .documentStart || t == some .documentEnd || t == some .streamEnd || t == none

def check (ts : Array (Positioned YamlToken)) : Nat × Nat × Array (Nat × Nat × Bool) := Id.run do
  let mut checked := 0
  let mut bad := #[]
  for i in [:ts.size] do
    if ts[i]!.val.isNodeProperty && flowNesting ts i == 0 then
      checked := checked+1
      if let .alias _ := ts[i+1]!.val then bad := bad.push (i,i+1,false)
      if i+2 < ts.size && ts[i+1]!.val.isNodeProperty && ts[i+2]!.val.isNodeProperty then bad := bad.push (i,i+2,true)
  return (checked,checked,bad)

def main : IO Unit := do
  let mut seed := 9432971
  let mut scanned := 0
  let mut checked := 0
  let mut successes := 0
  let mut bad := 0
  for _ in [:300000] do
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
      let (a,b,bs) := check ts
      checked := checked + a
      successes := successes+b
      for (i,q,m) in bs do
        bad := bad+1
        if bad ≤ 25 then IO.println s!"REFUTER {repr s} {i}→{q} map={m} TOKENS {repr (ts.map (·.val))}"
  IO.println s!"inputs=300000 scanned={scanned} checks={checked} successes={successes} refuters={bad}"
