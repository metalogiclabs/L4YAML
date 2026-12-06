import Lean
import RunReceipt
import L4YAML.Proofs.Scanner.RegisterWitness
open Lean L4YAML L4YAML.Scanner
namespace QuestionReplacementControl
def stateAfter (source : String) : Nat → Option ScannerState
  | 0 => some (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed source)
  | n+1 => do
    let sc ← stateAfter source n
    (scanNextToken sc).toOption.join
def main : IO Unit := do
  let source := "?\n  ? a\n  ? b\n  : c\n: d\n"
  let before := stateAfter source 3
  let after := stateAfter source 4
  let oldMarks := before.map L4YAML.Proofs.RegisterWitness.markedCols
  let newMarks := after.map L4YAML.Proofs.RegisterWitness.markedCols
  let oldLines := before.map (·.pendingKeys)
  let newLines := after.map (·.pendingKeys)
  let prepared := before.bind fun sc => (scanNextToken_preprocess sc).toOption.join.map Prod.fst
  let prepMarks := prepared.map L4YAML.Proofs.RegisterWitness.markedCols
  let prepLines := prepared.map (·.pendingKeys)
  let accepted := (scan source).isOk
  IO.println (Json.mkObj [("source",toJson source),("accepted",toJson accepted),
    ("before-marks",toJson oldMarks),("after-marks",toJson newMarks),
    ("before-pending-lines",toJson oldLines),("after-pending-lines",toJson newLines),
    ("prepared-marks",toJson prepMarks),("prepared-pending-lines",toJson prepLines)]).compress
  if !accepted || oldMarks != some [0,2] || newMarks != some [0,2] ||
      oldLines != some #[none,some 0,some 1] || newLines != some #[none,some 0,some 2] ||
      prepMarks != some [0] || prepLines != some #[none,some 0,none] then
    throw (IO.userError "question replacement control failed")
end QuestionReplacementControl
def main := QuestionReplacementControl.main
