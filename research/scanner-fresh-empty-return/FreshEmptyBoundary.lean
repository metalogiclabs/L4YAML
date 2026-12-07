import FreshEmptyExecuted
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
  for root in #[`FreshEmptyReturn.produce,`FreshEmptyReturn.complete_value_history] do
    let axioms ← collectAxioms root
    let admitted := #["_private.L4YAML.Proofs.Production.StreamAccum.0.L4YAML.Proofs.StreamAccum.dispatchBlockValue_full_prod._native.native_decide.ax_1_2",
      "_private.L4YAML.Proofs.Production.StreamAccum.0.L4YAML.Proofs.StreamAccum.dispatchBlockValue_full_prod._native.native_decide.ax_1_3"]
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless root == `FreshEmptyReturn.produce && admitted.contains claim.toString do
          throwError "Unexpected generic producer axiom: {root}: {claim}"
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Inherited literal replay failed: {claim}"
        replays := replays+1
    unless replays == (if root == `FreshEmptyReturn.produce then 2 else 0) do
      throwError "Generic producer profile changed: {root}: {axioms}"
    logInfo m!"Fresh-empty generic producer PASS: {root}; raw={axioms.size}; replay={replays}/{replays}"
  let root := `FreshEmptyExecuted.pairedFreshColon
  let used ← dependencyClosure root
  for required in #[``TPendingNode.colon_step,``MapSource.scanValue,
      ``MapSource.after_history,``trace_context_after_history,
      ``FlowMotion.open,``FlowMotion.close_path,``MapSource.flow_path,
      `FreshEmptyReturn.complete_value_history,`FreshEmptyReturn.produce,
      `FreshEmptyExecuted.freshRole,`FreshEmptyFixture.fullAccepted,
      `FreshEmptyExecuted.originalAtPrep,`FreshEmptyExecuted.closedCorr,
      `FreshEmptyExecuted.prepCorr,`FreshEmptyExecuted.rawColon,
      `FreshEmptyExecuted.completedHistory,`FreshEmptyExecuted.commentsAfterClose] do
    unless used.contains required do throwError "Disconnected actual fresh-key return: {required}"
  for forbidden in #[``ClosedFlowAt.implicit_key_from_span,
      `L4YAML.Proofs.Serialization.TraceOf.KeyConversion.trace_flowContent_toKey,
      `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.FlowMotion.implicit_key_of_runtime_role,
      `ImplicitKeyOpeningFixture.futureSequence,`ImplicitKeyOpeningFixture.route,
      `FrozenRootQuestionFixture.keyBody,`AlignedFlowOpeningFixture.actualContent,
      `RebuiltNestedFixture.closedOwner,`PrefixedNestedFixture.closedOwner,
      `FlowKeyFromCloseFixture.ownerPays,`ProducedImplicitKeyFixture.noBreak] do
    if used.contains forbidden then throwError "Fresh value was converted to old key or semantic oracle: {forbidden}"
  let built ← constructionClosure root
  let badArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  let control ← constructionClosure ``P171.traceOf_folded
  unless control.contains badArm do throwError "Bare-append construction control failed"
  if built.contains badArm then throwError "Fresh-key producer uses bare-document append"
  unless built.contains ``TBlockMapEntry.emptyKeyNode do throwError "Empty-key grammar constructor absent"
  let axioms ← collectAxioms root
  if axioms.contains ``sorryAx then throwError "sorryAx in actual fresh-key producer"
  if let some info := env.find? root then
    if info.type.getUsedConstantsAsSet.contains ``True then throwError "True escape in fresh-key conclusion"
  let mut replayed : Nat := 0
  for claim in axioms do
    unless standard.contains claim do
      unless ← L4YAML.replayBooleanAxiom claim do throwError "Fresh-key Boolean replay failed: {claim}"
      replayed := replayed+1
  logInfo m!"Actual accepted fresh-colon/current-owner producer PASS: raw={axioms.size}; replay={replayed}/{replayed}; dependencies={used.toList.length}"
  logInfo "Actual flow VALUE closes into completed S/T history; fresh colon constructs EMPTY key; same original map owner remains at current actual row."
  logInfo "Universal history/source production, all three R2 roots, openings, B/BF and ScanTraceGap remain OPEN. Zero universal roots retired. EOF independent."
