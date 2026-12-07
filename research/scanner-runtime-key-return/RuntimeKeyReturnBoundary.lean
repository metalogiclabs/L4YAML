import RuntimeLineReadBridge
import Lean
open Lean L4YAML.Proofs.CursorSpan L4YAML.Proofs.Serialization.TraceOf
set_option maxRecDepth 10000
private def dependencies (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let mut pending := [root]
  let mut used : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless used.contains name do
      used := used.insert name
      if let some info := env.find? name then pending := info.getUsedConstantsAsSet.toList ++ pending
  return used
run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  let roots := #[``Motion.source_span,``Motion.line_read,``full_flow_step_line_read,
    ``FlowClosePath.endpoint_corr,``FlowClosePath.line_read]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Runtime reconciliation exceeded standard foundations: {root}: {axioms}"
    logInfo m!"Runtime reconciliation standard boundary PASS: {root}: raw={axioms.size}"
  let step ← dependencies ``full_flow_step_line_read
  for required in #[``scanNextToken_motion_inFlow,``L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr,``Motion.source_span,``Motion.noBreak] do
    unless step.contains required do throwError "Full step lacks actual runtime/span producer: {required}"
  let path ← dependencies ``FlowClosePath.line_read
  for required in #[``StreamBridge.FlowClosePath.source_motion,``FlowClosePath.endpoint_corr,``Motion.line_read] do
    unless path.contains required do throwError "Actual first-close path producer disconnected: {required}"
  for used in #[step,path] do
    for bad in #[`ProducedImplicitKeyFixture.noBreak,`ImplicitKeyOpeningFixture.futureSequence,
        `L4YAML.Proofs.Serialization.TraceOf.ScanTraceGap] do
      if used.contains bad then throwError "Literal future-key/span or unproduced capstone premise in reconciliation: {bad}"
  logInfo "Five actual runtime/line-span reconciliation profiles PASS; standard foundations only"
  logInfo "Original/fresh post-close grammar routing and universal ownership/R2/B/BF/ScanTraceGap remain OPEN; zero universal roots retired"
