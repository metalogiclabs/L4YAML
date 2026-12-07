import MixedHistoryColonReturn
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.CouplingBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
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
  let pureRoots := #[``scanValue_rows_at_current,``sequenceFramePath_map_head,
    ``OriginalSequenceMapCompleted.owner_family,``OriginalSequenceMapCompleted.pending_content_pack_root,
    ``OriginalOwnedHistory.append]
  /- These two scanner-bundle producers invoke existing ScanBundle.step.
     Their 20 inherited computational Boolean claims are replayed under
     the SAME admission policy,not misclassified as standard-only. The
     initial classification failure is preserved in the source record. -/
  let producedRoots := #[``SequencePhysicalHistory.scan_bundle,``OriginalOwnedSegment.scan_bundle,
    ``OriginalSequenceMapKeyCompleted.actual_colon_value_frames,
    ``OriginalSequenceMapCompleted.actual_dash,``OriginalOwnedSegment.preserve,``OriginalOwnedHistory.preserve]
  let actualRoots := #[``SequenceMapCycleExecuted.first,``SequenceMapCycleExecuted.returned,
    ``SequenceMapCycleExecuted.secondKey,``SequenceMapCycleExecuted.second,``SequenceMapCycleExecuted.connected,
    ``MixedHistoryExecuted.pendingHistory,``MixedHistoryExecuted.history,``MixedHistoryExecuted.pendingRoot,
    ``MixedHistoryExecuted.finalRoot,``MixedHistoryExecuted.family,``MixedHistoryExecuted.strictPending,
    ``MixedHistoryExecuted.strictCompleted,``MixedHistoryExecuted.strictValue,``MixedHistoryExecuted.connected,
    ``MixedHistoryColonReturn.first,``MixedHistoryColonReturn.returnedFamily,``MixedHistoryColonReturn.second,
    ``MixedHistoryColonReturn.finalFamily,``MixedHistoryColonReturn.connected]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Original forbidden-construction control lost"
  let shape := (← getConstInfo ``OriginalSequenceMapCompleted.mk).type.getUsedConstantsAsSet
  for required in #[``SeqSlotPair,``SeqTraceRetain,``KeyFrames,``TResumeFrames,``sequenceFramePath,
      ``MappingSourcePairs,``DocBridge.TSLYamlStream,``TPendingNode,``Fin,``ScannerState.indents] do
    unless shape.contains required do throwError "Original mixed root/open actual route lost:{required}"
  if shape.contains ``True then throwError "True escape in mixed completed interface"
  for name in #[``OriginalOwnedSegment.sequence,``OriginalOwnedSegment.question,``OriginalOwnedSegment.key,
      ``OriginalOwnedSegment.colonValue,``OriginalOwnedSegment.mapDash] do
    let operational := (← getConstInfo name).type.getUsedConstantsAsSet
    for forbidden in #[``Owner,``TraceOwner,``SeqSlotPair,``SeqTraceRetain,``MapSourcePair,``MapTraceRetain,
        ``OriginalOwnedAt,``OriginalSequencePending,``OriginalSequenceMapPending,``OriginalSequenceMapKeyCompleted,
        ``OriginalSequenceMapCompleted,``KeyFrames,``TResumeFrames,``SBlockIndented,``TBlockIndented,``TLYamlStream,``True] do
      if operational.contains forbidden then throwError "Semantic history/coverage premise:{name}:{forbidden}"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in pureRoots ++ producedRoots ++ actualRoots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original mixed history"
    if pureRoots.contains root then
      unless axioms.all standard.contains do throwError "Mixed standard profile exceeded:{root}:{axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Original mixed Boolean admission failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Original mixed history constructs forbidden bare append:{root}"
    logInfo m!"Mixed-history profile PASS:{root};raw={axioms.size};replay={replay}/{replay};fresh={fresh};cached={usedCache}"
  logInfo m!"Mixed-history admissions:unique={unique};admissions={admissions};cached={cached}"
  for root in #[``OriginalSequenceMapKeyCompleted.actual_colon_value_frames,``OriginalSequenceMapCompleted.actual_dash] do
    let mut ty := (← getConstInfo root).type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``MapOpening,``SeqSlotPair,``SeqTraceRetain,``MapSourcePair,
          ``MapTraceRetain,``SBlockIndented,``TBlockIndented,``TLYamlStream,``KeyFrames,``TResumeFrames,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Caller after-semantic escape:{root}:{forbidden}"
      ty := body
  let history ← dependencyClosure ``OriginalOwnedHistory.preserve
  for required in #[``OriginalOwnedHistory.rec,``OriginalOwnedSegment.preserve,``SequencePhysicalHistory.preserve,
      ``OriginalSequencePending.actual_question_frames,``OriginalSequenceMapPending.actual_key,
      ``OriginalSequenceMapKeyCompleted.actual_colon_value_frames,``OriginalSequenceMapCompleted.actual_dash] do
    unless history.contains required do throwError "Scoped mixed finite induction disconnected:{required}"
  let value ← dependencyClosure ``OriginalSequenceMapKeyCompleted.actual_colon_value_frames
  for required in #[``actual_marked_colon_physical,``scanValue_selected_consumed,``scanValue_rows_at_current,
      ``actual_proper_block_leaf,``SBlockMapEntry.explicit,``TBlockMapEntry.explicit,
      ``KeyFrames.mapLevel,``TResumeFrames.level,``sequenceFramePath_map_head] do
    unless value.contains required do throwError "Actual own-colon/value/open frame production lost:{required}"
  let returned ← dependencyClosure ``OriginalSequenceMapCompleted.actual_dash
  for required in #[``preprocess_original_top,``RowsFrom.prefix,``sequenceFramePath_prefix,
      ``KeyFrames.pop,``TResumeFrames.pop,``KeyFrames.seqNext,``TResumeFrames.seqNext,``TPendingNode.dash_step] do
    unless returned.contains required do throwError "Actual map dedent/original sequence resumption lost:{required}"
  for root in #[``MixedHistoryExecuted.pendingRoot,``MixedHistoryExecuted.finalRoot,``MixedHistoryExecuted.family,
      ``MixedHistoryExecuted.strictPending,``MixedHistoryExecuted.strictCompleted,``MixedHistoryExecuted.strictValue,
      ``MixedHistoryExecuted.connected,``MixedHistoryColonReturn.first,``MixedHistoryColonReturn.connected] do
    let used ← dependencyClosure root
    for required in #[``OriginalOwnedHistory.preserve,``OriginalOwnedSegment.preserve,
        ``OriginalSequencePending.actual_question_frames,``OriginalSequenceMapPending.actual_key,
        ``OriginalSequenceMapKeyCompleted.actual_colon_value_frames,``OriginalSequenceMapCompleted.actual_dash] do
      unless used.contains required do throwError "Actual mixed induction/source/return disconnected:{root}:{required}"
    for forbidden in #[`OriginalFramesExecuted.connectedRoot,`OriginalFramesExecuted.finalFamily,
        `CommonFamilyExecuted.closedFamily,`RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.originalOwnerAfterValue,
        ``FrozenRootQuestion,``RebuiltQuestionFlow] do
      if used.contains forbidden then throwError "Foreign semantic fixture substituted:{root}:{forbidden}"
  let pending ← dependencyClosure ``MixedHistoryExecuted.strictPending
  unless pending.contains ``OriginalSequencePending.pending_block_pack do throwError "Exact pendingBlock.h_kslot packet lost"
  let content ← dependencyClosure ``MixedHistoryExecuted.strictCompleted
  unless content.contains ``OriginalSequenceMapCompleted.pending_content_pack_root do throwError "Exact outer pendingBlockContent.h_kslot packet lost"
  let strict ← dependencyClosure ``MixedHistoryExecuted.strictValue
  unless strict.contains ``Owner.own_value_line do throwError "Exact closeThenBlock.h_vpack packet lost"
  let ancestor ← dependencyClosure ``MixedHistoryColonReturn.connected
  for required in #[``CompletedOwnerFamily.actual_colon_value,``TraceOwner.completed_value,
      ``MixedHistoryExecuted.family,``MixedHistoryColonReturn.marks,``MixedHistoryColonReturn.finalMarks] do
    unless ancestor.contains required do throwError "Original mixed history→ancestor return lost:{required}"
  logInfo "SAME original root/new mapping source survives actual key→own colon/value→actual enclosing sequence return→second mapping item."
  logInfo "One finite mixed operational-history induction includes prior proper/empty sequence histories and repeated mapping-item cycles;no depth/step bound."
  logInfo "Four real root/nested compact/landed chains USE induction and derive all3 exact outer-root R2 packets,then ancestor colon/value returns."
  logInfo "Operational-domain coverage/all scanner phases still OPEN;this is not total B or independent qualification."
  logInfo "Original broad implicitContinue ban/P171 positive control/native independence unchanged;all3 GLOBAL R2/B/BF/ScanTraceGap OPEN;retirements0."
