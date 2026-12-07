import ExecutedKeyOpeningFixture
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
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
  for name in #[``FlowClosePath.unique,``colon_dispatch_of_next,``flow_content_as_sequence,``ClosedFlowAt.inline_sequence_route] do
    let axioms ← collectAxioms name
    unless axioms.all standard.contains do throwError "Executed key generic law exceeded standard foundations: {name}: {axioms}"
    logInfo m!"Executed-key standard boundary PASS: {name}: raw={axioms.size}"
  for root in #[`ExecutedKeyOpeningFixture.routeFromAcceptedExecution,
      `ExecutedKeyOpeningFixture.executedUnderRunOpening] do
    let used ← dependencyClosure root
    for required in #[``FlowMotion.open,``FlowMotion.step,``FlowMotion.accepted_close,
        ``RunReceipt.first_flow_close,``FlowClosePath.unique,
        ``ClosedFlowAt.inline_sequence_route,``colon_dispatch_of_next,
        `ExecutedKeyOpeningFixture.keyColonStep,``L4YAML.Proofs.StreamAccum.dispatchBlockValue_full_prod,
        `ExecutedKeyOpeningFixture.observedPath,`ExecutedKeyOpeningFixture.producedClosed] do
      unless used.contains required do throwError "Disconnected real accepted key route: {root}: {required}"
    for forbidden in #[`ImplicitKeyOpeningFixture.futureSequence,`ImplicitKeyOpeningFixture.route,
        `ImplicitKeyOpeningFixture.actualOpen,`RebuiltNestedFixture.closedOwner,
        `PrefixedNestedFixture.closedOwner,`FlowKeyFromCloseFixture.ownerPays] do
      if used.contains forbidden then throwError "Written future key/route or old owner oracle: {root}: {forbidden}"
    let built ← constructionClosure root
    let badArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    let control ← constructionClosure ``P171.traceOf_folded
    unless control.contains badArm do throwError "Forbidden construction control failed"
    if built.contains badArm then throwError "Executed key route uses bare-document append"
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in executed key route"
    let mut replayed : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Executed key Boolean replay failed: {root}: {claim}"
        replayed := replayed+1
    logInfo m!"Actual execution-derived under-run outer route/opening boundary PASS: {root}; raw={axioms.size}; replay={replayed}/{replayed}; dependencies={used.toList.length}"
  let opening ← dependencyClosure `ExecutedKeyOpeningFixture.executedUnderRunOpening
  for required in #[``FlowAt.open_from_route,``MapSource.flow_path,
      `ImplicitHistoryFixture.advancedSourceS,`ImplicitHistoryFixture.advancedTraceContext] do
    unless opening.contains required do throwError "Opening or same original context disconnected: {required}"
  logInfo "Future closed flow content and outer route now come from actual accepted execution and actual colon; no written future key. TImplicitKey at blockKey context remains OPEN. Fixed under-run case only: universal openings/R2/B/BF remain OPEN."
