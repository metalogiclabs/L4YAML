import MotionActualFixture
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
  for name in #[``RunReceipt.first_flow_close,``MapSource.transport_arrays,
      ``MapSource.flow_dispatch,``MapSource.flow_step,``MapSource.flow_path] do
    let axioms ← collectAxioms name
    unless axioms.all standard.contains do throwError "Accepted-run or original-source law exceeded standard foundations: {name}: {axioms}"
    logInfo m!"Accepted-run/source standard boundary PASS: {name}: raw={axioms.size}"
  let oldStep ← collectAxioms ``FlowAt.step
  let oldOpen ← collectAxioms ``FlowAt.open_from_route
  for name in #[``FlowMotion.step,``FlowMotion.open,``FlowMotion.close_path,``FlowMotion.accepted_close] do
    let axioms ← collectAxioms name
    let inherited := if name == ``FlowMotion.open then oldOpen else oldStep
    unless axioms.all (fun a => standard.contains a || inherited.contains a) do
      throwError "Route-free motion introduced an additional axiom: {name}: {axioms}"
    let used ← dependencyClosure name
    for forbidden in #[``FlowRoute,``FlowInv,``FlowAt.step,``FlowAt.open_from_route,
        `ImplicitKeyOpeningFixture.futureSequence,`ImplicitKeyOpeningFixture.route] do
      if used.contains forbidden then throwError "Route-free motion depends on semantic route or future oracle: {name}: {forbidden}"
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Motion inherited Boolean replay failed: {name}: {claim}"
        replays := replays+1
    logInfo m!"Route-free motion inherited boundary PASS: {name}: raw={axioms.size}; replay={replays}/{replays}"
  let root := `MotionActualFixture.underRunActualFuture
  let used ← dependencyClosure root
  for required in #[``FlowMotion.open,``FlowMotion.step,``FlowMotion.accepted_close,
      ``RunReceipt.first_flow_close,``MapSource.flow_path,
      `ImplicitHistoryFixture.advancedSourceS,`ImplicitHistoryFixture.advancedTraceContext,
      `ImplicitHistoryFixture.actualUnderRun,`ImplicitHistoryFixture.acceptedFuture] do
    unless used.contains required do throwError "Disconnected real accepted-future source: {required}"
  for forbidden in #[``FlowRoute,``FlowInv,``FlowAt.step,``FlowAt.open_from_route,
      `ImplicitKeyOpeningFixture.futureSequence,`ImplicitKeyOpeningFixture.actualOpen,
      `RebuiltNestedFixture.closedOwner,`PrefixedNestedFixture.closedOwner] do
    if used.contains forbidden then throwError "Future syntax/route or owner oracle in actual motion: {forbidden}"
  let constructed ← constructionClosure root
  let badArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  let control ← constructionClosure ``P171.traceOf_folded
  unless control.contains badArm do throwError "Forbidden construction control failed"
  if constructed.contains badArm then throwError "Actual future source uses bare-document append"
  let axioms ← collectAxioms root
  if axioms.contains ``sorryAx then throwError "sorryAx in route-free actual future"
  let mut replays : Nat := 0
  for claim in axioms do
    unless standard.contains claim do
      unless ← L4YAML.replayBooleanAxiom claim do throwError "Actual future Boolean replay failed: {claim}"
      replays := replays+1
  logInfo m!"Actual under-run future content/cursor/events and SAME original map source PASS: raw={axioms.size}; replay={replays}/{replays}; dependencies={used.toList.length}"
  logInfo "No outer route/future syntax witness; accepted execution produces the first close. Implicit-key context conversion, following colon and universal original-source production remain OPEN. No universal root retired."
