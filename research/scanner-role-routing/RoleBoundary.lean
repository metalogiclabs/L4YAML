import FreshEmptyActualFixture
import EmptyValueSequence
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
private def roleDependencies (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let mut pending := [root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless seen.contains name do
      seen := seen.insert name
      if let some info := env.find? name then
        let used := info.type.getUsedConstantsAsSet ++
          ((info.value? (allowOpaque := true)).map Expr.getUsedConstantsAsSet).getD {}
        pending := used.toList ++ pending
  return seen

run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  let roots := #[``MapSource.empty_value_ancestors,``empty_value_trace_resume,
    ``empty_colon_step_from_history,``fresh_colon_indents,
    ``PairedMapSource.after_history,``PairedMapSource.reindex,``PairedMapSource.preprocess,
    ``fresh_colon_source_row,``PairedMapSource.fresh_colon,
    ``unwind_keeps_row,``preprocess_keeps_row,``PairedMapSource.preprocess_survives,
    ``flow_dispatch_of_depth_change,``flow_dispatch_close_shape,``flow_exit_flags,
    ``next_preprocessed,``flow_exit_comment_gate,``fresh_colon_landing,
    ``MapValueHead.surface,``MapValueHead.trace,``PairedMapSource.value_flow_route,
    ``PairedMapSource.flow_step,``PairedMapSource.flow_dispatch,``MapSource.content_floor,
    ``PairedMapSource.flow_path,``closed_flow_value_source,``PairedMapSource.flow_value_history,
    ``MapSource.empty_value_indentless,``MapSource.empty_value_pending_block,
    ``MapSource.empty_value_pending_content]
  let mut standardRoots : Nat := 0
  for root in roots do
    let axioms ← collectAxioms root
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Role producer claim failed: {root}: {claim}"
        replays := replays+1
    if replays == 0 then standardRoots := standardRoots+1
    if #[``empty_colon_step_from_history,``PairedMapSource.fresh_colon].contains root then
      unless axioms.size == 5 && replays == 2 do throwError "Colon producer profile changed: {root}"
    else
      unless replays == 0 do throwError "Standard-only producer acquired a nonstandard dependency: {root}"
    logInfo m!"Role producer PASS: {root}; raw={axioms.size}; closed Boolean replay={replays}/{replays}"
  logInfo m!"General role producers: {roots.size}; standard-only profiles: {standardRoots}"
  unless roots.size == 30 && standardRoots == 28 do throwError "Role producer roster changed"
  let root := `FreshEmptyActualFixture.verifiedFreshReturn
  let used ← roleDependencies root
  for required in #[``PairedMapSource.fresh_colon,``empty_colon_step_from_history,
    ``PairedMapSource.flow_value_history,``closed_flow_value_source,``MapValueHead.trace,
    ``PairedMapSource.flow_path,``PairedMapSource.preprocess_survives,``unwind_keeps_row,
    ``fresh_colon_landing,``flow_exit_comment_gate,``colon_dispatch_of_next,
    ``StreamBridge.TPendingNode.colon_step,`FreshEmptyActualFixture.actualPath,
    `FreshEmptyActualFixture.originalSourceS,`FreshEmptyActualFixture.fullAccepted] do
    unless used.contains required do throwError "Fresh-key consumer disconnected: {required}"
  for forbidden in #[`ProducedImplicitKeyFixture.actualKey,`ProducedKeyColonFixture.actualKeyColon,
    `ProducedKeyColonFixture.currentOriginalSource,`ImplicitHistoryFixture.advancedSourceS,
    `ImplicitHistoryFixture.advancedTraceContext,`MotionActualFixture.actualMotion,
    `ImplicitKeyOpeningFixture.futureSequence,`RebuiltNestedFixture.closedOwner,
    `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue] do
    if used.contains forbidden then throwError "Old fixed-example owner/future node or bare-document append: {forbidden}"
  let axioms ← collectAxioms root
  let mut replays : Nat := 0
  for claim in axioms do
    unless standard.contains claim do
      unless ← L4YAML.replayBooleanAxiom claim do throwError "Fresh-key current-phase claim failed: {claim}"
      replays := replays+1
  logInfo m!"Actual accepted fresh-key return PASS: raw={axioms.size}; closed Boolean replay={replays}/{replays}"
  unless axioms.size == 117 && replays == 114 do throwError "Actual role consumer profile changed"
  logInfo "Both original S/T mapping sources and actual T value park retained. Fresh-empty-key sequence payloads are conditional producers; global birth/all-phase B/BF/R2 remain OPEN."
