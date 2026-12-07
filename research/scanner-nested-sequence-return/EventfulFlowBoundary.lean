import EventfulFlowContextExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
private def construction (root : Name) : CoreM NameSet := do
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
  let pure := #[``MapOpening.eventful_implicit_frames,``SeqSlotPair.eventful_map_completion]
  let operational := #[``FlowMotion.actual_implicit_key,``EventfulFlowExecuted.firstSource,
    ``EventfulFlowExecuted.secondSurface,``EventfulFlowExecuted.source,``EventfulFlowExecuted.actualKey,``EventfulFlowExecuted.actualFrames,
    ``EventfulFlowExecuted.accepted]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← construction ``P171.traceOf_folded).contains bad do throwError "Original construction-ban positive control lost"
  let mut validated : NameSet := {}
  for root in pure++operational do
    liftM <| IO.eprintln s!"Audit-start:{root}"
    if (← construction root).contains bad then throwError "Forbidden bare append:{root}"
    let axioms ← collectAxioms root
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Open event composition gained nonstandard assumptions:{root}:{axioms}"
    let mut fresh : Nat := 0
    let mut cached : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        if claim == ``sorryAx then throwError "sorryAx in eventful key path"
        if validated.contains claim then cached := cached+1
        else
          unless ← L4YAML.replayBooleanAxiom claim do throwError "Eventful key Boolean claim failed:{claim}"
          validated := validated.insert claim
          fresh := fresh+1
    logInfo m!"Eventful flow boundary PASS:{root};raw={axioms.size};fresh={fresh};cached={cached}"
  let route ← construction ``MapOpening.eventful_implicit_frames
  for closed in #[`L4YAML.Proofs.StreamAccum.KeyFrames.close,
      `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TResumeFrames.close] do
    if route.contains closed then throwError "Premature original tail closure:{closed}"
  let key ← construction ``FlowMotion.actual_implicit_key
  for required in #[``L4YAML.Proofs.SavedFramePath.original_key_after_path,
      ``FlowMotion.close_path,``FlowMotion.source_motion,``content_inline_colon,
      ``L4YAML.Proofs.Serialization.TraceOf.KeyConversion.trace_flowContent_toKey] do
    unless key.contains required do throwError "Actual key producer disconnected:{required}"
  let executed ← construction ``EventfulFlowExecuted.actualFrames
  for required in #[``FlowMotion.actual_implicit_key,``FlowMotion.open,``FlowMotion.close_path,
      ``EventfulFlowExecuted.secondSurface,``EventfulFlowExecuted.path,``EventfulFlowExecuted.flags,
      ``MapOpening.eventful_implicit_frames] do
    unless executed.contains required do throwError "Executed anchored flow not connected:{required}"
  for old in #[`ProducedImplicitKeyFixture.actualKey,`ProducedImplicitKeyFixture.noBreak,
      `ExecutedKeyOpeningFixture.producedClosed] do
    if executed.contains old then throwError "Old concrete key fixture:{old}"
  logInfo "Actual anchored flow key+colon preserves exact key event delta:four root/nested compact/landed inputs,two successive keys each,eight real closes;second key consumes nonempty prefix. Both internal open-tail composition laws are standard-only."
  logInfo "Operational original sequence source/opening→flow→eventful value park→actual sequence return integration is still OPEN;this is NOT universal R2/B/BF closure."
