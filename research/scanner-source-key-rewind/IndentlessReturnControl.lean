import Lean
import RunReceipt
import L4YAML.Proofs.Scanner.RegisterWitness
open Lean L4YAML L4YAML.Scanner
namespace IndentlessReturnControl
def stateAfter (source : String) : Nat → Option ScannerState
  | 0 => some (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed source)
  | n+1 => do
    let sc ← stateAfter source n
    (scanNextToken sc).toOption.join
end IndentlessReturnControl
def main : IO Unit := do
  let cases : List (String × Nat × Nat × List Nat × List Nat) := [
    ("?\n  k:\n  - a\n  ? h\n  : i\n: b\n",7,9,[0,2],[0]),
    ("?\n  k:\n  -\n    ? h\n    : i\n: b\n",6,8,[0,4],[0])]
  for (source,hStep,iStep,hExpected,iExpected) in cases do
    let accepted := (scan source).isOk
    let hMarks := (IndentlessReturnControl.stateAfter source hStep).map L4YAML.Proofs.RegisterWitness.markedCols
    let iMarks := (IndentlessReturnControl.stateAfter source iStep).map L4YAML.Proofs.RegisterWitness.markedCols
    IO.println (Json.mkObj [("source",toJson source),("full-scan-accepts",toJson accepted),
      ("after-key-marks",toJson hMarks),("after-value-marks",toJson iMarks)]).compress
    if !accepted || hMarks != some hExpected || iMarks != some iExpected then
      throw (IO.userError "indentless returned-question control failed")
