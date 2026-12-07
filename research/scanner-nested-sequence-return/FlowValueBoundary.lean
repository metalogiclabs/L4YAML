import FlowValueR2
import FlowValueOriginalAncestorReturn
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
  let roots:=#[``FlowValueOriginalExecuted.initial,``FlowValueOriginalExecuted.park,
    ``FlowValueOriginalExecuted.firstPark,``FlowValueOriginalExecuted.completeFirst,
    ``FlowValueOriginalExecuted.returnedOriginal,``FlowValueOriginalExecuted.secondMapping,``FlowValueOriginalExecuted.family,
    ``FlowValueOriginalExecuted.strictPending,``FlowValueOriginalExecuted.strictCompleted,``FlowValueOriginalExecuted.strictValue,
    ``FlowValueOriginalExecuted.cannotEraseActualValue,
    ``FlowValueOriginalAncestorReturn.first,``FlowValueOriginalAncestorReturn.returnedFamily,
    ``FlowValueOriginalAncestorReturn.second,``FlowValueOriginalAncestorReturn.finalFamily,``FlowValueOriginalAncestorReturn.connected]
  let banned:=`L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← construction ``P171.traceOf_folded).contains banned do throwError "Original ban positive control lost"
  let mut validated : NameSet:={}
  for root in roots do
    if (← construction root).contains banned then throwError "Forbidden bare append:{root}"
    let axioms←collectAxioms root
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
    logInfo m!"Connected eventful VALUE/return PASS:{root};raw={axioms.size};fresh={fresh};cached={cached}"
    let mut ty:=(← getConstInfo root).type
    while let .forallE _ binder body _:=ty do
      for forbidden in #[``Owner,``TraceOwner,``MapOpening,``SeqSlotPair,``SeqTraceRetain,
          ``MapSourcePair,``MapTraceRetain,``OriginalSequenceMapCompleted,
          ``KeyFrames,``TResumeFrames,``TImplicitKey,``SImplicitKey,
          ``L4YAML.Surface.SBlockNode,``TBlockNode,``TLYamlStream,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Caller after-semantic flow value input:{root}:{forbidden}"
      ty:=body
  let connected←construction ``FlowValueOriginalAncestorReturn.connected
  for required in #[``OriginalSequencePending.actual_flow_value_park,
      ``FlowMotion.actual_implicit_key_from_path,``OriginalSequenceImplicitValue.actual_flow_value,
      ``OriginalSequenceMapCompleted.actual_dash,``FlowValueOriginalExecuted.returnedOriginal,
      ``FlowValueOriginalExecuted.secondMapping,``CompletedOwnerFamily.actual_colon_value,
      ``FlowValueOriginalAncestorReturn.marks,``FlowValueOriginalAncestorReturn.finalMarks] do
    unless connected.contains required do throwError "Actual connected flow value lineage lost:{required}"
  for (packet,required) in #[( ``FlowValueOriginalExecuted.strictPending,``OriginalSequencePending.pending_block_pack),
      (``FlowValueOriginalExecuted.strictCompleted,``OriginalSequenceMapCompleted.pending_content_pack_root),
      (``FlowValueOriginalExecuted.strictValue,``Owner.own_value_line),
      (``FlowValueOriginalExecuted.cannotEraseActualValue,``OriginalSequenceMapCompleted.cannot_erase_value_events)] do
    unless (← construction packet).contains required do throwError "Exact source/consumer or erasure control disconnected:{packet}:{required}"
  logInfo "Eight actual root/nested compact/landed anchored-key inputs use arbitrary-event flow VALUE production,real SAME-slot sequence return,second eventful key,scalar value and BOTH ancestor returns. Exact define/use/value/key event order retained;all3 SCOPED R2 packets produced;erasing the actual nonempty value delta is refuted."
  logInfo "These fixtures validate the generic producer connection;they do not prove total phase coverage. Universal B/BF/all3 GLOBAL R2/remaining ScanTraceGap OPEN;universal retirements0."
