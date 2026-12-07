import ProducedKeyColonFixture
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
  let families := #[``TFlowNode,``TFlowContent,``TCFlowJsonContent,``TCFlowJsonNode,
    ``TFlowSequence,``TFlowSeqEntries,``TFlowSeqEntry,``TFlowMapping,``TFlowMapEntries,``TFlowMapEntry]
  let mut constructors : Nat := 0
  for kind in families do
    match env.find? kind with
    | some (.inductInfo info) => constructors := constructors+info.ctors.length
    | _ => throwError "Missing real trace flow inductive: {kind}"
  logInfo m!"Trace key family metadata: types={families.size}; actual constructor arms={constructors}"
  for root in #[``trace_props_toKey,``trace_flowNode_toKey,``trace_flowContent_toKey,
      ``trace_scFlowJsonContent_toKey,``trace_scFlowJsonNode_toKey,``trace_flowSequence_toKey,
      ``trace_flowSeqEntries_toKey,``trace_flowSeqEntry_toKey,``trace_flowMapping_toKey,
      ``trace_flowMapEntries_toKey,``trace_flowMapEntry_toKey,
      ``TImplicitKey.to_surface,``ClosedFlowAt.implicit_key_from_span,``MapSource.scanValue,
      `ProducedImplicitKeyFixture.noBreak] do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Event-preserving key conversion exceeded standard foundations: {root}: {axioms}"
    if let some info := env.find? root then
      if info.type.getUsedConstantsAsSet.contains ``True then throwError "True escape in key conversion conclusion: {root}"
    logInfo m!"Trace-key standard boundary PASS: {root}: raw={axioms.size}"
  for root in #[`ProducedImplicitKeyFixture.actualKey,`ProducedKeyColonFixture.actualKeyColon,
      `ProducedKeyColonFixture.pairedKeyColon] do
    let used ← dependencyClosure root
    for required in #[``FlowMotion.accepted_close,``RunReceipt.first_flow_close,
        ``ClosedFlowAt.implicit_key_from_span,``trace_flowContent_toKey,
        `ExecutedKeyOpeningFixture.producedClosed,`ProducedImplicitKeyFixture.noBreak,
        ``colon_dispatch_of_next,`ExecutedKeyOpeningFixture.keyColonStep] do
      unless used.contains required do throwError "Disconnected actual trace-key producer: {root}: {required}"
    for forbidden in #[`ImplicitKeyOpeningFixture.futureSequence,`ImplicitKeyOpeningFixture.route,
        `FrozenRootQuestionFixture.keyBody,`AlignedFlowOpeningFixture.actualContent,
        `RebuiltNestedFixture.closedOwner,`PrefixedNestedFixture.closedOwner,
        `FlowKeyFromCloseFixture.ownerPays] do
      if used.contains forbidden then throwError "Written key or old semantic oracle: {root}: {forbidden}"
    let built ← constructionClosure root
    let badArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    let control ← constructionClosure ``P171.traceOf_folded
    unless control.contains badArm do throwError "Bad-construction control failed"
    if built.contains badArm then throwError "Implicit key producer uses bare-document append"
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in actual trace-key producer"
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Trace-key Boolean replay failed: {root}: {claim}"
        replays := replays+1
    logInfo m!"Actual implicit-key/current-colon boundary PASS: {root}; raw={axioms.size}; replay={replays}/{replays}; dependencies={used.toList.length}"
  let paired ← dependencyClosure `ProducedKeyColonFixture.pairedKeyColon
  for required in #[``TPendingNode.colon_step,``MapSource.scanValue,
      ``L4YAML.Proofs.Serialization.TraceOf.OwnerSource.MapSource.after_history,
      ``L4YAML.Proofs.Serialization.TraceOf.OwnerSource.trace_context_after_history,
      `ProducedKeyColonFixture.currentOriginalSource,`ProducedKeyColonFixture.actualRows] do
    unless paired.contains required do throwError "Current source or actual T colon consumer disconnected: {required}"
  logInfo "Same events and span preserved through blockKey conversion; actual full colon consumes it; SAME original S/T contexts remain at current row. No written key or True/native semantic oracle."
  logInfo "Fixed key span no-break is kernel-proved. Universal scanner-line/span production, universal openings/R2/B/BF and unconditional scanner trace remain OPEN."
