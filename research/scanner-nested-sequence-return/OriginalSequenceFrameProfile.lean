import OriginalFramesExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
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
  let pureRoots := #[``KeyFrames.pop,``KeyFrames.seqNext,``KeyFrames.substitute,``TResumeFrames.substitute,
    ``SeqSlotPair.item_frames,``SequenceItemContext.item_frames,``SequenceItemContext.route_frames,
    ``rowFrame_width,``sequenceFramePath_reindex,``sequenceFramePath_top,``sequenceFramePath_push,``RowsFrom.prefix,
    ``sequenceFramePath_prefix,``sequenceFramePath_head,``sequenceFramePath_width,
    ``SequenceTraceOrigins.original_frames_at,``SequenceTraceOrigins.original_frames,``OriginalSequencePending.fill_context,
    ``OriginalSequencePending.original_source,``OriginalSequencePending.trace_origins,
    ``OriginalSequenceCompleted.owner_family,``OriginalSequencePending.empty_completed,``OriginalSequencePending.empty_owner_family,
    ``OriginalSequencePending.pending_block_pack,
    ``OriginalSequenceCompleted.pending_content_pack,``SequencePhysicalStep.actual,``SequencePhysicalHistory.append]
  let producedRoots := #[``OriginalSequencePending.actual_push,``OriginalSequencePending.actual_leaf,
    ``OriginalSequenceCompleted.actual_dash,``OriginalSequencePending.actual_empty_dash,``SequencePhysicalStep.preserve,``SequencePhysicalHistory.preserve]
  let actualRoots := #[``OriginalFramesExecuted.initial,``OriginalFramesExecuted.pushStep,
    ``OriginalFramesExecuted.leafStep,``OriginalFramesExecuted.continuationStep,
    ``OriginalFramesExecuted.pendingHistory,``OriginalFramesExecuted.history,
    ``OriginalFramesExecuted.pendingRoot,``OriginalFramesExecuted.connectedRoot,
    ``OriginalFramesExecuted.finalFamily,``OriginalFramesExecuted.strictPending,
    ``OriginalFramesExecuted.strictCompleted,``OriginalFramesExecuted.connected]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do
    throwError "Original forbidden-construction positive control lost"
  for name in #[``OriginalSequencePending.mk,``OriginalSequenceCompleted.mk] do
    let shape := (← getConstInfo name).type.getUsedConstantsAsSet
    for required in #[``SeqSlotPair,``SeqTraceRetain,``sequenceFramePath,``KeyFrames,``TResumeFrames,
        ``TPendingNode,``DocBridge.TSLYamlStream,``MappingSourcePairs,``Fin,``ScannerState.indents] do
      unless shape.contains required do throwError "One-root actual frame linkage lost:{name}:{required}"
    for forbidden in #[``SequenceTraceOrigins,``True] do
      if shape.contains forbidden then throwError "Independent current-source/True escape:{name}:{forbidden}"
  for name in #[``SequencePhysicalStep.push,``SequencePhysicalStep.leaf,``SequencePhysicalStep.dash,``SequencePhysicalStep.emptyDash] do
    let shape := (← getConstInfo name).type.getUsedConstantsAsSet
    for forbidden in #[``Owner,``TraceOwner,``SeqSlotPair,``SeqTraceRetain,``SequenceTraceOrigins,
        ``OriginalSequencePending,``OriginalSequenceCompleted,``OriginalSequenceAt,``KeyFrames,``TResumeFrames,
        ``SBlockIndented,``TBlockIndented,``TLYamlStream,``True] do
      if shape.contains forbidden then throwError "Semantic history/coverage premise:{name}:{forbidden}"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in pureRoots ++ producedRoots ++ actualRoots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original frame history"
    if pureRoots.contains root then
      unless axioms.all standard.contains do throwError "Original-frame standard profile exceeded:{root}:{axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Original-frame Boolean admission failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Original frame history constructs forbidden bare append:{root}"
    logInfo m!"Original-frame profile PASS: {root}; raw={axioms.size}; replay={replay}/{replay}; fresh={fresh}; cached={usedCache}"
  logInfo m!"Original-frame admissions:unique={unique};admissions={admissions};cached={cached}"
  for root in producedRoots do
    let mut ty := (← getConstInfo root).type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``SequenceItemContext,``SeqSlotPair,``SeqTraceRetain,
          ``SIndent,``SSLComments,``TBlockIndented,``SBlockIndented,``TDepth0,``TLYamlStream,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then
          throwError "Original-frame caller after-source/layout/owner escape:{root}:{forbidden}"
      ty := body
  for root in #[``OriginalFramesExecuted.pendingRoot,``OriginalFramesExecuted.connectedRoot,
      ``OriginalFramesExecuted.finalFamily,``OriginalFramesExecuted.strictPending,
      ``OriginalFramesExecuted.strictCompleted,``OriginalFramesExecuted.connected] do
    let used ← dependencyClosure root
    for required in #[``SequenceTraceOrigins.original_frames_at,``OriginalSequencePending.actual_push,
        ``OriginalSequencePending.actual_leaf,``OriginalSequenceCompleted.actual_dash,
        ``SequencePhysicalHistory.preserve,``SequencePhysicalStep.preserve,
        ``OriginalSequencePending.original_source,``KeyFrames.substitute,``TResumeFrames.substitute,
        ``KeyFrames.seqNext,``TResumeFrames.seqNext,``KeyFrames.pop,``TResumeFrames.pop,
        ``sequenceFramePath_prefix,``RowsFrom.prefix,``preprocess_original_top,
        ``preprocess_original_row,``unwind_original_row,``OriginalFramesExecuted.dashObservations] do
      unless used.contains required do throwError "Disconnected same-root finite history:{root}:{required}"
    for forbidden in #[``FrozenRootQuestion,``RebuiltQuestionFlow,`RebuiltNestedFixture.closedOwner,
        `RebuiltNestedFixture.originalOwnerAfterValue,`TracePrefixFixture.separated,
        `NestedReturnExecuted.produced,`NestedReturnExecuted.completed,`NestedReturnExecuted.finalFamily] do
      if used.contains forbidden then throwError "Separate phase/semantic fixture substituted:{root}:{forbidden}"
  let connected ← dependencyClosure ``OriginalFramesExecuted.connected
  for required in #[``OriginalSequenceCompleted.owner_family,``OriginalFramesExecuted.marked,``OriginalFramesExecuted.accepted] do
    unless connected.contains required do throwError "Actual original family/marks/acceptance disconnected:{required}"
  let pending ← dependencyClosure ``OriginalFramesExecuted.strictPending
  unless pending.contains ``OriginalSequencePending.pending_block_pack do throwError "Exact pendingBlock.h_kslot consumer disconnected"
  let completed ← dependencyClosure ``OriginalFramesExecuted.strictCompleted
  unless completed.contains ``OriginalSequenceCompleted.pending_content_pack do throwError "Exact pendingBlockContent.h_kslot consumer disconnected"
  logInfo "ONE original root/slot and ACTUAL row-derived S/T frames survive arbitrary finite proper-sequence push/read/matching-row histories."
  logInfo "Operational history contains actual steps/physical guards only;it does not assert total scanner-phase coverage."
  logInfo "Four depth3 executions use the induction through TWO enclosing returns;both exact sequence R2 packets and shared original family derive;marks[0]/[0,2]."
  logInfo "Original constructor ban/P171 positive control and native independence unchanged;no current-source field or after-semantic premise."
  logInfo "All3 global R2 roots,universal all-phase ownership/B/BF andremaining ScanTraceGap OPEN;universal retirements0."
