import UnderRunExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.KeyConversion
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
private def dependencyClosure (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let mut pending := [root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then pending := info.getUsedConstantsAsSet.toList ++ pending
  return seen
/- ConstantInfo.getUsedConstantsAsSet deliberately enumerates ALL
   constructors of every mentioned inductive type (Lean FoldConsts.lean).
   That closure remains correct for required dependencies, but cannot test
   whether a proof CONSTRUCTS a forbidden grammar arm. The construction
   closure follows actual declaration types/values, omitting constructor
   rosters. An existing real counterexample must trip this gate. -/
private def constructionClosure (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let mut pending := [root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then
        let body := match info.value? (allowOpaque := true) with
          | some value => value.getUsedConstantsAsSet
          | none => ({} : NameSet)
        pending := (info.type.getUsedConstantsAsSet ++ body).toList ++ pending
  return seen


run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  let env ← getEnv
  for root in #[`OpeningKeyOrigin.whites_span_safe,`OpeningKeyOrigin.comments_in_whites_start_zero,
      `OpeningKeyOrigin.fresh_key_of_post_flag,`OpeningKeyOrigin.under_run_fresh_origin,
      `OpeningKeyOrigin.depth0_under_run_origin,`OpeningKeyOrigin.actual_under_run_origin] do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Under-run origin exceeded standard foundations: {root}: {axioms}"
    if let some info := env.find? root then
      if info.type.getUsedConstantsAsSet.contains ``True then throwError "True escape in origin statement"
    logInfo m!"Universal under-run origin standard profile PASS: {root}; raw={axioms.size}"
  for root in #[`OpeningKeyOrigin.original_key_of_actual_under_run,
      `UnderRunExecuted.actualKey,`UnderRunExecuted.pairedCurrent] do
    let used ← dependencyClosure root
    for required in #[`OpeningKeyOrigin.actual_under_run_origin,`OpeningKeyOrigin.under_run_fresh_origin,
        ``L4YAML.Proofs.StreamAccum.PendingNode.arm_or_col,``L4YAML.Proofs.StreamAccum.preprocess_flow_thread,
        ``L4YAML.Proofs.SavedFramePath.original_key_after_path,``FlowMotion.implicit_key_of_original_frame,
        ``FlowClosePath.source_motion,``scanValue_validation_of_success] do
      unless used.contains required do throwError "Disconnected original-key origin: {root}: {required}"
    for forbidden in #[`ProducedImplicitKeyFixture.noBreak,`ProducedImplicitKeyFixture.actualKey,
        `ProducedKeyColonFixture.actualKeyColon,`ProducedKeyColonFixture.pairedKeyColon,
        `ImplicitKeyOpeningFixture.futureSequence,`ImplicitKeyOpeningFixture.route,
        `FrozenRootQuestionFixture.keyBody,`AlignedFlowOpeningFixture.actualContent,
        `RebuiltNestedFixture.closedOwner,`PrefixedNestedFixture.closedOwner] do
      if used.contains forbidden then throwError "Literal break/key or old semantic oracle: {root}: {forbidden}"
    let built ← constructionClosure root
    let badArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    let control ← constructionClosure ``P171.traceOf_folded
    unless control.contains badArm do throwError "Bare-append positive control failed"
    if built.contains badArm then throwError "Under-run origin/key uses bare-document append"
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in origin-produced key"
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Origin/key Boolean replay failed: {claim}"
        replays := replays+1
    logInfo m!"Origin-produced original-key/current-colon boundary PASS: {root}; raw={axioms.size}; replay={replays}/{replays}"
  let paired ← dependencyClosure `UnderRunExecuted.pairedCurrent
  for required in #[``TPendingNode.colon_step,``MapSource.scanValue,
      `ProducedKeyColonFixture.currentOriginalSource,``MapSource.after_history,``trace_context_after_history] do
    unless paired.contains required do throwError "Current original S/T source or actual colon disconnected: {required}"
  logInfo "Actual UNDER-RUN branch universally produces fresh saved origin from existing depth-zero S phase; no supplied opening-line equality; actual guard-derived key drives actual current colon and same original owner."
  logInfo "Earlier-key role, finished-opening phase, universal source/history/B/BF and all three R2 roots/ScanTraceGap remain OPEN; zero universal R2 roots retired."
