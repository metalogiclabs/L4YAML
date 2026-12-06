import Lean
import RunReceipt
open Lean L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf

def prefixAt (source : String) : Nat → Option ScannerState
  | 0 => some (StreamBridge.scanSeed source)
  | n+1 => do
    let sc ← prefixAt source n
    (scanNextToken sc).toOption.join

def main : IO Unit := do
  let accepted := ["", "a\n", "[a]\n", "[a]: b\n", "? &a g\n: w\n? !t h\n: *a\n"]
  let accepts := accepted.all fun source => (scan source).isOk
  let continued := accepted.all fun source =>
    (List.range 7).all fun n => match prefixAt source n with
      | none => true
      | some sc => (scanLoop sc ((source.utf8ByteSize+1)*4)).isOk
  let source := "-\n[a]: b\n"
  let control := prefixAt source 2
  let reached := control.isSome
  let inFlow := control.any fun sc => sc.flowLevel > 0
  let laterRefused := control.any fun sc => !(scanLoop sc ((source.utf8ByteSize+1)*4)).isOk
  let rejected := !(scan source).isOk
  IO.println (Json.mkObj [
    ("all-five-accepted-inputs",toJson accepts),
    ("every-observed-accepted-prefix-continues",toJson continued),
    ("negative-prefix-reached",toJson reached),
    ("negative-prefix-in-flow",toJson inFlow),
    ("negative-prefix-later-refused",toJson laterRefused),
    ("negative-full-scan-refused",toJson rejected)]).compress
  if !accepts || !continued || !reached || !inFlow || !laterRefused || !rejected then
    throw (IO.userError "accepted-run domain control failed")
