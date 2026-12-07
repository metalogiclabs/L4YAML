import ExecutionKeyFixture
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Proofs.CursorSpan
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

private def dependencies (root : Name) (constructors : Bool := true) : CoreM NameSet := do
  let env ← getEnv
  let mut pending := [root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless seen.contains name do
      seen := seen.insert name
      if let some info := env.find? name then
        let used := if constructors then info.getUsedConstantsAsSet else
          info.type.getUsedConstantsAsSet ++
            ((info.value? (allowOpaque := true)).map Expr.getUsedConstantsAsSet).getD {}
        pending := used.toList ++ pending
  return seen

run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  let env ← getEnv
  let mut producers : Nat := 0
  for (name,info) in env.constants do
    if (`L4YAML.Proofs.CursorSpan).isPrefixOf name && info.isTheorem then
      let axioms ← collectAxioms name
      unless axioms.all standard.contains do throwError "Source-motion producer exceeds standard foundations: {name}: {axioms}"
      producers := producers+1
  logInfo m!"Universal source-motion producers PASS: {producers}; standard foundations only"
  for root in #[``FlowClosePath.source_motion,``FlowMotion.source_motion,``scanValue_validation_of_success] do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Runtime path unexpectedly depends on semantic/native evidence: {root}"
    logInfo m!"Universal runtime path PASS: {root}; raw={axioms.size}"
  let badArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← dependencies `P171.traceOf_folded false).contains badArm do
    throwError "Bare-document construction control did not fire"
  for root in #[`ExecutionKeyFixture.actualKey,`ExecutionKeyFixture.actualKeyColon,`ExecutionKeyFixture.pairedCurrentPhase] do
    let used ← dependencies root
    for required in #[``FlowMotion.implicit_key_of_runtime_role,``scanNextToken_runtime_motion_inFlow,
        ``Motion.noBreak,``scanValue_validation_of_success,``FlowClosePath.source_motion,
        `ExecutionKeyFixture.savedOriginalLine,`ExecutionKeyFixture.actualOpeningDispatch,
        `ExecutedKeyOpeningFixture.observedPath] do
      unless used.contains required do throwError "Execution bridge is disconnected: {root}: {required}"
    for forbidden in #[`ProducedImplicitKeyFixture.noBreak,`ProducedImplicitKeyFixture.actualKey,
        `ProducedKeyColonFixture.actualKeyColon,`ImplicitKeyOpeningFixture.futureSequence,
        `ImplicitKeyOpeningFixture.route,`FrozenRootQuestionFixture.keyBody,
        `RebuiltNestedFixture.closedOwner,`PrefixedNestedFixture.closedOwner] do
      if used.contains forbidden then throwError "Old literal span/key/owner oracle still used: {root}: {forbidden}"
    if (← dependencies root false).contains badArm then throwError "Bare-document append in new source-span consumer"
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in new source-span consumer"
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Closed Boolean replay failed: {root}: {claim}"
        replays := replays+1
    logInfo m!"Execution-derived current phase PASS: {root}; raw={axioms.size}; replay={replays}/{replays}"
  let paired ← dependencies `ExecutionKeyFixture.pairedCurrentPhase
  for required in #[``TPendingNode.colon_step,`ProducedKeyColonFixture.currentOriginalSource,
      ``L4YAML.Proofs.Serialization.TraceOf.OwnerSource.MapSource.scanValue] do
    unless paired.contains required do throwError "Current original S/T source consumer disconnected: {required}"
  logInfo "No literal noBreak proof or semantic key oracle. Same events and original map source reach actual colon. Universal original key/source alignment, block roles/R2/B/BF and unconditional scanner trace remain OPEN."
