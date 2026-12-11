import Lean
import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open Lean L4YAML.Proofs.Serialization.TraceOf.StreamBridge

run_cmd do
  let env ← getEnv
  let fields := (getStructureFields env ``ScanTraceGap).toList
  logInfo m!"ScanTraceGap fields: {fields}"
  unless fields == [`seed, `block, `flowOpen, `flowStep, `flowClose] do
    throwError "unexpected scanner-trace fields"
  for n in [``goOut_unwindIndents, ``preprocess_none_of_scanNextToken_none,
      ``unwind_streamEnd_events, ``finish_of_tdepth0] do
    let ax ← Lean.collectAxioms n
    logInfo m!"{n} uses {ax}"
    unless ax.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
      throwError "unexpected axiom in {n}"
  let some ci := env.find? ``scanLoop_trace_of_gap | throwError "missing scanner fold"
  let some body := ci.value? (allowOpaque := true) | throwError "missing fold proof"
  unless body.getUsedConstants.contains ``finish_of_tdepth0 do
    throwError "fold never calls finish_of_tdepth0"
  logInfo "The scanner fold consumes finish_of_tdepth0."
