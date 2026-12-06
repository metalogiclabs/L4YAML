import Lean
import R2Retained
open L4YAML L4YAML.Scanner L4YAML.Proofs.StreamAccum.PointerRoute Lean

def input : String := "? ? ?\n    : w\n    ? h\n    : i\n  : y\n: z\n"
def stateAt : Nat → Option ScannerState
  | 0 => some ((ScannerState.mk' input).emit .streamStart)
  | n+1 => do let s ← stateAt n; (scanNextToken s).toOption.join
def foundAt (n : Nat) : Bool :=
  match stateAt n with
  | none => false
  | some s => (detectDocument ⟨input.toList,0⟩ (readCursor s) s).isSome

def main : IO Unit := do
  let reached := (stateAt 6).isSome
  let initial := foundAt 3
  let returned := foundAt 6
  let accepted := (scan input).isOk
  IO.println (Json.mkObj [("actual-returned-question-reached",toJson reached),
    ("full-scan-accepts",toJson accepted),("initial-source-detected",toJson initial),
    ("same-width-returned-source-detected",toJson returned),
    ("status",toJson "REFUTED: old source detector is not universal at actual key slots")]).compress
  if !reached || !accepted || !initial || returned then
    throw (IO.userError "pre-proof source-detector control changed")
