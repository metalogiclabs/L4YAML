import PlainLineRead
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
  let roots := #[``quoted_blank_loop_read,``quoted_fold_read,``hex_digits_read,``hex_escape_read,``escape_read,
    ``double_loop_read,``single_loop_read,``double_read,``single_read,
    ``plain_blank_loop_state,``plain_blank_read,``block_fold_read,``plain_loop_read,``plain_read]
  for root in roots do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Scalar read exceeded standard foundations: {root}: {axioms}"
    logInfo m!"Scalar-read standard boundary PASS: {root}: raw={axioms.size}"
    let used ← dependencies root
    for bad in #[``L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ,
        `L4YAML.Proofs.Serialization.TraceOf.ScanTraceGap,`ProducedImplicitKeyFixture.noBreak,
        `L4YAML.Proofs.Serialization.TraceOf.FlowInv,`L4YAML.Proofs.Serialization.TraceOf.FlowRoute] do
      if used.contains bad then throwError "Native helper/semantic/key premise in actual scalar reader: {root}: {bad}"
  let double ← dependencies ``double_read
  for required in #[``double_loop_read,``escape_read,``hex_digits_read,``quoted_fold_read,``newline_read,``LineRead.trans] do
    unless double.contains required do throwError "Actual double-quoted producer disconnected: {required}"
  let single ← dependencies ``single_read
  for required in #[``single_loop_read,``quoted_fold_read,``newline_read,``LineRead.trans] do
    unless single.contains required do throwError "Actual single-quoted producer disconnected: {required}"
  let plain ← dependencies ``plain_read
  for required in #[``plain_loop_read,``quoted_fold_read,``block_fold_read,``plain_blank_loop_state,``LineRead.trans] do
    unless plain.contains required do throwError "Actual plain-scalar/rollback producer disconnected: {required}"
  logInfo m!"All {roots.size} actual scalar/fold/escape/rollback laws use standard foundations only"
  logInfo "Block scalars are outside this source; actual flow dispatch, implicit-role line guard and universal ownership/R2/B/BF/ScanTraceGap remain OPEN; zero universal roots retired"
