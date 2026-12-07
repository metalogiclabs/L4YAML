import OriginalImplicitEventReturn
import ActualOriginalFlowValuePark
import EventfulOriginalR2
import EventfulOriginalAncestorReturn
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
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  let pure := #[``OriginalSequenceImplicitValue.current_events,
    ``OriginalSequenceImplicitValue.cannot_erase_key_events,``FrozenOriginalSequence.restrict]
  let roots := #[``OriginalSequenceImplicitValue.actual_leaf_with_key_events,
    ``OriginalSequenceImplicitValue.actual_leaf,
    ``OriginalSequenceImplicitValue.actual_value_return_with_key_events,
    ``FlowClosePath.scan_bundle,``FlowMotion.original_key_cursor,``FlowMotion.original_key_spaces,
    ``OriginalSequencePending.actual_flow_value_park,
    ``EventfulOriginalExecuted.initial,``EventfulOriginalExecuted.park,
    ``EventfulOriginalExecuted.firstPark,``EventfulOriginalExecuted.firstMapping,
    ``EventfulOriginalExecuted.returnedOriginal,``EventfulOriginalExecuted.sameSlotChain,
    ``EventfulOriginalExecuted.secondMapping,``EventfulOriginalExecuted.family,
    ``EventfulOriginalExecuted.strictPending,``EventfulOriginalExecuted.strictCompleted,``EventfulOriginalExecuted.strictValue,
    ``EventfulOriginalAncestorReturn.first,``EventfulOriginalAncestorReturn.returnedFamily,
    ``EventfulOriginalAncestorReturn.second,``EventfulOriginalAncestorReturn.finalFamily,
    ``EventfulOriginalAncestorReturn.connected]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← construction ``P171.traceOf_folded).contains bad do throwError "Construction-ban positive control lost"
  let mut validated : NameSet := {}
  for root in pure++roots do
    if (← construction root).contains bad then throwError "Forbidden bare append:{root}"
    let axioms ← collectAxioms root
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Current event projection/erasure law gained assumptions:{root}:{axioms}"
    let mut fresh : Nat := 0
    let mut cached : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        if claim == ``sorryAx then throwError "sorryAx in eventful value/return"
        if validated.contains claim then cached := cached+1
        else
          unless ← L4YAML.replayBooleanAxiom claim do throwError "Eventful value Boolean claim failed:{claim}"
          validated := validated.insert claim
          fresh := fresh+1
    logInfo m!"Eventful live value/return PASS:{root};raw={axioms.size};fresh={fresh};cached={cached}"
  let generic ← collectAxioms ``OriginalSequenceImplicitValue.actual_leaf_with_key_events
  let wrapper ← collectAxioms ``OriginalSequenceImplicitValue.actual_leaf
  unless generic==wrapper do throwError "Existing scalar value wrapper changed assumption set"
  unless wrapper.size==54 do throwError "Existing exact54 raw scalar profile changed:{wrapper.size}"
  for root in roots do
    let mut ty := (← getConstInfo root).type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``MapOpening,``SeqSlotPair,``SeqTraceRetain,
          ``MapSourcePair,``MapTraceRetain,``OriginalSequenceMapCompleted,
          ``KeyFrames,``TResumeFrames,``TImplicitKey,``SImplicitKey,
          ``L4YAML.Surface.SBlockNode,``TBlockNode,``TLYamlStream,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Caller after-semantic value/return input:{root}:{forbidden}"
      ty := body
  let actual ← construction ``OriginalSequenceImplicitValue.actual_value_return_with_key_events
  for required in #[``OriginalSequenceImplicitValue.actual_leaf_with_key_events,
      ``OriginalSequenceMapCompleted.actual_dash,``ScanBundle.step] do
    unless actual.contains required do throwError "Actual original value/return disconnected:{required}"
  let park ← construction ``OriginalSequencePending.actual_flow_value_park
  for required in #[``FlowMotion.open,``FlowMotion.actual_implicit_key,``FlowMotion.original_key_spaces,
      ``OriginalSequencePending.original_source,``OriginalSequencePending.freeze,
      ``FrozenOriginalSequence.restrict,``FrozenOriginalSequence.flow_path,``MapOpening.trace_sequence_frames,``TPendingNode.colon_step] do
    unless park.contains required do throwError "Actual flow to live value park disconnected:{required}"
  let connected ← construction ``EventfulOriginalAncestorReturn.connected
  for required in #[``OriginalSequencePending.actual_flow_value_park,
      ``OriginalSequenceImplicitValue.actual_value_return_with_key_events,
      ``EventfulOriginalExecuted.sameSlotChain,``CompletedOwnerFamily.actual_colon_value,
      ``EventfulOriginalAncestorReturn.marks,``EventfulOriginalAncestorReturn.finalMarks] do
    unless connected.contains required do throwError "Connected original eventful cycle/ancestor return missing:{required}"
  for (packet,required) in #[( ``EventfulOriginalExecuted.strictPending,``OriginalSequencePending.pending_block_pack),
      (``EventfulOriginalExecuted.strictCompleted,``OriginalSequenceMapCompleted.pending_content_pack_root),
      (``EventfulOriginalExecuted.strictValue,``Owner.own_value_line)] do
    unless (← construction packet).contains required do throwError "Exact original R2 packet disconnected:{packet}:{required}"
  logInfo "Live implicit value carries pre-key original source prefix separately from consumed key delta. Actual scalar value and real dedented dash return SAME original root/slot with delta exactly once;old empty-delta API and54/51 assumption profile preserved."
  logInfo "Actual eventful flow key→colon→value→real sequence return→second mapping→both ancestor returns connected on four controlled inputs. SAME original slot and both anchor events retained;all3 exact scoped R2 packets supplied. Total operational-domain R2/B/BF/ScanTraceGap remain OPEN;no universal root retired."
