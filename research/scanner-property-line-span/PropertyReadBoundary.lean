import FlowContentLineRead
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf.LineSpan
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
  let roots := #[``advance_any_read,``anchor_name_loop_read,``anchor_alias_read,
    ``verbatim_loop_read,``tag_suffix_loop_read,``tag_handle_loop_read,
    ``verbatim_tag_read,``secondary_tag_read,``named_tag_read,``tag_read,``flow_content_read]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Property/content reader exceeded standard foundations: {root}: {axioms}"
    logInfo m!"Property/content standard boundary PASS: {root}: raw={axioms.size}"
  let content ← dependencies ``flow_content_read
  for required in #[``anchor_alias_read,``tag_read,``verbatim_tag_read,``secondary_tag_read,``named_tag_read,
      ``double_read,``single_read,``plain_read,``quoted_fold_read,``advance_any_read,``LineRead.trans] do
    unless content.contains required do throwError "Actual flow-content reader disconnected: {required}"
  for bad in #[``L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ,
      `L4YAML.Proofs.Serialization.TraceOf.ScanTraceGap,`ProducedImplicitKeyFixture.noBreak,
      `L4YAML.Proofs.Serialization.TraceOf.FlowInv,`L4YAML.Proofs.Serialization.TraceOf.FlowRoute,
      `L4YAML.Proofs.ScalarCoupling.scanBlockScalar_corr] do
    if content.contains bad then throwError "Unproduced semantic/line premise or flow-block-scalar path in reader: {bad}"
  logInfo m!"All {roots.size} property/actual-flow-content reader profiles use standard foundations only"
  logInfo "Complete scanNextToken flow steps and saved implicit-key line coupling remain OPEN; original ownership/R2/B/BF/ScanTraceGap roots retired: zero"
