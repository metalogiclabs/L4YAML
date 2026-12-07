import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner L4YAML.CharPredicates

namespace LineSpanControl
def betweenBytes : List Char → Nat → Nat → List Char
  | [], _, _ => []
  | c :: cs, first, last =>
    if last = 0 then []
    else if first = 0 then c :: betweenBytes cs 0 (last-c.utf8Size)
    else betweenBytes cs (first-c.utf8Size) (last-c.utf8Size)

def observation (a b : ScannerState) : Bool :=
  a.input == b.input && a.inputEnd == b.inputEnd && a.offset ≤ b.offset &&
  a.line ≤ b.line && (a.line != b.line ||
    (betweenBytes a.input.toList a.offset b.offset).all (fun c => !isLineBreakBool c))

def inputs : List String := ["", "[]", "[a]", "[[a],{b: c}]\n",
  "k:\n[a]: b\n", "k:\r\n[a]: b\r\n", "k:\r[a]: b\r",
  "k:\n[a,\n b]: c\n", "k:\n  [a,\n   b]\n", "[\"é\",'λ',雪]\n",
  "[\"a\\nb\"]\n", "[\"a\nb\"]\n", "[&x a,*x]\n", "[!t a]\n",
  "? ? [a]\n  : b\n: c\n", "k: |\n  first\n  second\n", "%YAML 1.2\n---\na\n", "\uFEFFk:\n[a]: b\n"]

def stepRows : Nat → ScannerState → List Bool
  | 0, _ => []
  | fuel+1, sc => match scanNextToken sc with
    | .ok (some next) => observation sc next :: stepRows fuel next
    | _ => []

def advanceChecks : List Bool :=
  (inputs ++ ["\n","\r","\r\n","é\r\n雪"]).flatMap fun s =>
    let start := {ScannerState.mk' s with line := 7}
    [observation start start.advance, observation start (consumeNewline start)]

def fullChecks : List Bool := inputs.flatMap fun s =>
  stepRows ((s.utf8ByteSize+1)*4) (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed s)

example : advanceChecks.all id = true := by native_decide
example : fullChecks.all id = true := by native_decide
-- The coordinate field alone is insufficient: a fabricated equal-line
-- endpoint after a newline must fail the source-span check.
example : observation (ScannerState.mk' "a\nb")
    {ScannerState.mk' "a\nb" with offset := 2, col := 0} = false := by native_decide
end LineSpanControl

def main : IO Unit := do
  IO.println s!"primitive checks={LineSpanControl.advanceChecks.length}; pass={LineSpanControl.advanceChecks.all id}"
  IO.println s!"actual token transitions={LineSpanControl.fullChecks.length}; pass={LineSpanControl.fullChecks.all id}"
