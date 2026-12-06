import Lean
import RunReceipt
import L4YAML.Proofs.Scanner.RegisterWitness
open Lean L4YAML L4YAML.Scanner

def findDash (sc : ScannerState) : Nat → Option ScannerState
  | 0 => none
  | n+1 => match scanNextToken sc with
    | .ok (some next) =>
      if next.tokens.back?.map (·.val) == some .blockEntry then some next else findDash next n
    | _ => none

def main : IO Unit := do
  let cases := [("- a\n",true),("k:\n- a\n",false),
    ("? a\n:\n- b\n",false),("?\n  k:\n  - a\n: b\n",false)]
  for (source,expectedKind) in cases do
    let atDash := findDash (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed source) 30
    let accepts := (scan source).isOk
    let actualKind := atDash.bind fun sc => sc.indents.back?.map (·.isSequence)
    let marks := atDash.map L4YAML.Proofs.RegisterWitness.markedCols
    let block := atDash.any fun sc => sc.flowLevel == 0
    IO.println (Json.mkObj [("source",toJson source),("full-scan-accepts",toJson accepts),
      ("actual-dash-reached-in-block",toJson block),("actual-top-is-sequence",toJson actualKind),
      ("actual-marked-columns",toJson marks)]).compress
    if !accepts || !block || actualKind != some expectedKind then
      throw (IO.userError "row-kind/grammar-role control failed")
