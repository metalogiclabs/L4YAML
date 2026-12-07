import Lean
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open Lean
run_cmd do
  let fields := getStructureFields (← getEnv)
    ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.ScanTraceGap
  logInfo m!"ScanTraceGap fields: {fields}"
  unless fields.size == 5 do
    throwError "expected five remaining scanner-trace fields, found {fields.size}"
  if fields.any (fun name => name.getString! == "finish") then
    throwError "the EOF field is still present"
