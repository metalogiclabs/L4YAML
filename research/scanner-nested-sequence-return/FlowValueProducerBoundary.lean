import OriginalImplicitFlowValue
import FlowValueEventLaws
import ActualOriginalFlowValuePark
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.StreamAccum L4YAML.Surface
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
  let standard:=#[``propext,``Classical.choice,``Quot.sound]
  let pure:=#[``OriginalSequenceMapCompleted.current_events,``OriginalSequenceMapCompleted.cannot_erase_value_events,
    ``flow_close_offset_pos,``proper_value_flow_separation]
  let roots:=#[``OriginalSequenceImplicitValue.actual_flow_value,``OriginalSequencePending.actual_flow_value_park]
  let banned:=`L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← construction ``P171.traceOf_folded).contains banned do throwError "Original ban positive control lost"
  let mut validated : NameSet:={}
  for root in pure++roots do
    if (← construction root).contains banned then throwError "Forbidden bare append:{root}"
    let axioms←collectAxioms root
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Pure event/physical proof gained assumptions:{root}:{axioms}"
    let mut fresh : Nat:=0
    let mut cached : Nat:=0
    for claim in axioms do
      unless standard.contains claim do
        if claim==``sorryAx then throwError "sorryAx:{root}"
        if validated.contains claim then cached:=cached+1
        else
          unless ← L4YAML.replayBooleanAxiom claim do throwError "Boolean replay failed:{root}:{claim}"
          validated:=validated.insert claim
          fresh:=fresh+1
    logInfo m!"Eventful flow VALUE producer PASS:{root};raw={axioms.size};fresh={fresh};cached={cached}"
  for root in roots do
    let mut ty:=(← getConstInfo root).type
    while let .forallE _ binder body _:=ty do
      for forbidden in #[``Owner,``TraceOwner,``MapOpening,``SeqSlotPair,``SeqTraceRetain,
          ``MapSourcePair,``MapTraceRetain,``OriginalSequenceMapCompleted,
          ``KeyFrames,``TResumeFrames,``TImplicitKey,``SImplicitKey,
          ``L4YAML.Surface.SBlockNode,``TBlockNode,``TLYamlStream,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Caller after-semantic flow value input:{root}:{forbidden}"
      ty:=body
  let value←construction ``OriginalSequenceImplicitValue.actual_flow_value
  for required in #[``FlowMotion.open,``FlowMotion.close_path,``proper_value_flow_separation,
    ``flow_close_original_rows,``TPendingNode.pendingContent,``OriginalSequenceMapCompleted.mk,
    ``SeqSlotPair.reindex,``SeqTraceRetain.reindex] do
    unless value.contains required do throwError "Value producer disconnected:{required}"
  let park←construction ``OriginalSequencePending.actual_flow_value_park
  unless park.contains ``FlowMotion.actual_implicit_key_from_path do throwError "Physical closing guard not consumed"
  logInfo "Generic arbitrary first-close path produces original-root completion with exact key and VALUE events;nonempty event erasure refuted. Original scalar API unchanged. Universal B/BF/all3 global R2/remaining ScanTraceGap OPEN."
