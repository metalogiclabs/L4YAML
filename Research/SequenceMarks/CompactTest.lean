import L4YAML.Parser.Composition
import L4YAML.Proofs.Production.StreamAccum
open L4YAML L4YAML.Scanner L4YAML.TokenParser
def stepsOf (s : String) : Option (List (ScannerState × ScannerState)) := Id.run do
  let s0 := (ScannerState.mk' s).emit .streamStart
  let s0 := match s0.peek? with
    | some '\uFEFF' => s0.consumeBOM
    | _ => s0
  let mut sc := s0
  let mut acc : List (ScannerState × ScannerState) := []
  for _ in [0:(s.utf8ByteSize + 1) * 4] do
    match scanNextToken sc with
    | .error _ => return none
    | .ok none => return some acc.reverse
    | .ok (some s') => acc := (sc, s') :: acc; sc := s'
  return none
-- A resumed dash can retain two questions. The later colon can spend
-- either mark, so a projection to the first list element loses a case.
open L4YAML.Proofs.RegisterWitness in
def resumedMarks (s : String) : Option (List Nat × Nat) := do
  let steps ← stepsOf s
  let (pre, _) ← steps.find? fun (_, post) => post.tokens.back?.map (·.val) == some .value
  let some (p, ':') ← (scanNextToken_preprocess pre).toOption | none
  guard (p.explicitKeyLine.isSome && p.explicitKeyCol == (p.col : Int))
  return (markedCols pre, p.col)
#guard (["? ? - a\n  : b\n: c", "? ? - a\n: c", "? ? ? - a\n    : b\n  : c\n: d", "? ? ? - a\n  : c\n: d", "? ? ? - a\n: d"].map fun s => (resumedMarks s,(parseYaml s).isOk)) == [(some ([0, 2], 2), true), (some ([0, 2], 0), true), (some ([0, 2, 4], 4), true), (some ([0, 2, 4], 2), true), (some ([0, 2, 4], 0), true)]
