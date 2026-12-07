import OriginalImplicitColonReturn
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CursorSpan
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
  let roots := #[``actual_scalar_key_layout,``scanValue_live_saved_key_no_tab,
    ``SavedScalarRead.original_cursor_of_walk,``SavedScalarRead.actual_colon_key_spaces,``ScalarKeyLayout.map_opening,
    ``actual_proper_block_node_at_or_right,``actual_proper_block_leaf_at_or_right,``actual_proper_block_leaf,
    ``OriginalSequencePending.actual_implicit_read,``OriginalSequenceImplicitRead.actual_colon,
    ``OriginalSequenceImplicitValue.actual_leaf,``OriginalOwnedSegment.scan_bundle,
    ``OriginalOwnedSegment.preserve,``OriginalOwnedHistory.preserve,
    ``OriginalImplicitExecuted.firstCompleted,``OriginalImplicitExecuted.pendingRoot,``OriginalImplicitExecuted.finalRoot,
    ``OriginalImplicitHistoryExecuted.pendingHistory,``OriginalImplicitHistoryExecuted.history,
    ``OriginalImplicitHistoryExecuted.pendingRoot,``OriginalImplicitHistoryExecuted.finalRoot,``OriginalImplicitHistoryExecuted.family,
    ``OriginalImplicitHistoryExecuted.strictPending,``OriginalImplicitHistoryExecuted.strictCompleted,``OriginalImplicitHistoryExecuted.strictValue,
    ``OriginalImplicitColonReturn.first,``OriginalImplicitColonReturn.returnedFamily,``OriginalImplicitColonReturn.second,
    ``OriginalImplicitColonReturn.finalFamily,``OriginalImplicitColonReturn.connected,
    ``ImplicitScalarKeyExecuted.rejected_guards,``ImplicitScalarKeyExecuted.accepted]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Original forbidden-construction control lost"
  for (record,required) in #[( ``OriginalSequenceImplicitRead.mk,
      #[``OriginalSequenceCompleted,``SavedScalarRead,``SeqSlotPair,``SeqTraceRetain,``ScalarKeyLayout,
        ``KeyFrames,``TResumeFrames,``ScannerState.indents,``sequenceFramePath]),
      (``OriginalSequenceImplicitValue.mk,
      #[``SeqSlotPair,``SeqTraceRetain,``MapSourcePair,``MapTraceRetain,``MappingSourcePairs,
        ``KeyFrames,``TResumeFrames,``SBlockNode,``TBlockNode,``DocBridge.TSLYamlStream,``TPendingNode,``ScannerState.indents])] do
    let shape := (← getConstInfo record).type.getUsedConstantsAsSet
    for name in required do
      unless shape.contains name do throwError "Same original scalar/key/value source/open-route link lost:{record}:{name}"
    if shape.contains ``True then throwError "True escape in original implicit phase"
  for constructor in #[``OriginalOwnedSegment.implicitRead,``OriginalOwnedSegment.implicitColon,``OriginalOwnedSegment.implicitValue] do
    let operational := (← getConstInfo constructor).type.getUsedConstantsAsSet
    for forbidden in #[``Owner,``TraceOwner,``SeqSlotPair,``SeqTraceRetain,``MapSourcePair,``MapTraceRetain,
        ``OriginalOwnedAt,``OriginalSequencePending,``OriginalSequenceImplicitRead,``OriginalSequenceImplicitValue,
        ``OriginalSequenceMapCompleted,``KeyFrames,``TResumeFrames,``MapOpening,``TImplicitKey,
        ``SBlockNode,``TBlockNode,``TLYamlStream,``True] do
      if operational.contains forbidden then throwError "Semantic implicit history/coverage premise:{constructor}:{forbidden}"
  for root in #[``OriginalSequencePending.actual_implicit_read,``OriginalSequenceImplicitRead.actual_colon,
      ``OriginalSequenceImplicitValue.actual_leaf] do
    let mut ty := (← getConstInfo root).type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``MapOpening,``SeqSlotPair,``SeqTraceRetain,``MapSourcePair,
          ``MapTraceRetain,``KeyFrames,``TResumeFrames,``TImplicitKey,``SImplicitKey,
          ``SBlockNode,``TBlockNode,``TLYamlStream,``BreakBetween,``SSeparateInLine,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Implicit public caller after-semantic/no-break escape:{root}:{forbidden}"
      ty := body
  let read ← dependencyClosure ``OriginalSequencePending.actual_implicit_read
  for required in #[``actual_saved_scalar_read,``OriginalSequencePending.actual_leaf,
      ``actual_scalar_key_layout,``SeqSlotPair.reindex,``SeqTraceRetain.reindex,``sequenceFramePath_reindex] do
    unless read.contains required do throwError "Original actual read/source/open alternatives disconnected:{required}"
  let colon ← dependencyClosure ``OriginalSequenceImplicitRead.actual_colon
  for required in #[``SavedScalarRead.actual_colon_key,``SavedScalarRead.actual_colon_key_spaces,
      ``scanValue_live_saved_key_no_tab,``ScalarKeyLayout.map_opening,``scanValue_implicit_rows,
      ``SeqSlotPair.map_child_source,``SeqTraceRetain.map,``MapOpening.sequence_frames,``MapOpening.trace_sequence_frames,
      ``KeyFrames.mapLevel,``TResumeFrames.level,``TPendingNode.colon_step,
      ``SBlockMapEntry.implicitKeyNode,``TBlockMapEntry.implicitKeyNode] do
    unless colon.contains required do throwError "Implicit successful colon/source/open geometry production lost:{required}"
  let value ← dependencyClosure ``OriginalSequenceImplicitValue.actual_leaf
  for required in #[``actual_proper_block_node_at_or_right,``ContentBridge.content_leaf_at,
      ``TPendingNode.pendingContent,``actual_leaf_silent,``sequenceFramePath_reindex] do
    unless value.contains required do throwError "Actual wider implicit value/completion/open frames disconnected:{required}"
  let history ← dependencyClosure ``OriginalOwnedHistory.preserve
  for required in #[``OriginalOwnedHistory.rec,``OriginalOwnedSegment.preserve,``SequencePhysicalHistory.preserve,
      ``OriginalSequencePending.actual_implicit_read,``OriginalSequenceImplicitRead.actual_colon,
      ``OriginalSequenceImplicitValue.actual_leaf,``OriginalSequenceMapCompleted.actual_dash,
      ``OriginalSequencePending.actual_question_frames,``OriginalSequenceMapPending.actual_key,
      ``OriginalSequenceMapKeyCompleted.actual_colon_value_frames] do
    unless history.contains required do throwError "Shared explicit/implicit finite history preservation lost:{required}"
  for root in #[``OriginalImplicitHistoryExecuted.pendingRoot,``OriginalImplicitHistoryExecuted.finalRoot,
      ``OriginalImplicitHistoryExecuted.family,``OriginalImplicitHistoryExecuted.strictPending,
      ``OriginalImplicitHistoryExecuted.strictCompleted,``OriginalImplicitHistoryExecuted.strictValue,
      ``OriginalImplicitColonReturn.first,``OriginalImplicitColonReturn.connected] do
    let used ← dependencyClosure root
    for required in #[``OriginalOwnedHistory.preserve,``OriginalSequencePending.actual_implicit_read,
        ``OriginalSequenceImplicitRead.actual_colon,``OriginalSequenceImplicitValue.actual_leaf,
        ``OriginalSequenceMapCompleted.actual_dash,``OriginalImplicitExecuted.initial,
        ``seed_question_trace_origins,``QuestionTraceOrigins.actual_dash] do
      unless used.contains required do throwError "Actual same-root implicit history/source/return disconnected:{root}:{required}"
    for forbidden in #[`OriginalFramesExecuted.connectedRoot,`OriginalFramesExecuted.finalFamily,
        `CommonFamilyExecuted.closedFamily,`RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.originalOwnerAfterValue,
        ``FrozenRootQuestion,``RebuiltQuestionFlow,`ProducedImplicitKeyFixture.actualKey,`ProducedImplicitKeyFixture.noBreak] do
      if used.contains forbidden then throwError "Foreign semantic/no-break fixture substituted:{root}:{forbidden}"
  let pending ← dependencyClosure ``OriginalImplicitHistoryExecuted.strictPending
  unless pending.contains ``OriginalSequencePending.pending_block_pack do throwError "Exact pendingBlock.h_kslot packet lost"
  let content ← dependencyClosure ``OriginalImplicitHistoryExecuted.strictCompleted
  unless content.contains ``OriginalSequenceMapCompleted.pending_content_pack_root do throwError "Exact original pendingBlockContent.h_kslot packet lost"
  let strict ← dependencyClosure ``OriginalImplicitHistoryExecuted.strictValue
  unless strict.contains ``Owner.own_value_line do throwError "Exact closeThenBlock.h_vpack packet lost"
  let ancestor ← dependencyClosure ``OriginalImplicitColonReturn.connected
  for required in #[``CompletedOwnerFamily.actual_colon_value,``TraceOwner.completed_value,
      ``OriginalImplicitHistoryExecuted.family,``OriginalImplicitColonReturn.marks,``OriginalImplicitColonReturn.finalMarks] do
    unless ancestor.contains required do throwError "Original implicit history→ancestor return lost:{required}"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  let mut standardOnly : Nat := 0
  for root in roots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original implicit history"
    if axioms.all standard.contains then standardOnly := standardOnly+1
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Original implicit Boolean admission failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Original implicit history constructs forbidden bare append:{root}"
    logInfo m!"Original-implicit profile PASS:{root};raw={axioms.size};replay={replay}/{replay};fresh={fresh};cached={usedCache}"
  logInfo m!"Original-implicit admissions:roots={roots.size};standardOnly={standardOnly};unique={unique};admissions={admissions};cached={cached}"
  logInfo "SAME original owner survives actual scalar reading→saved-key colon→wider value→actual dedented sequence dash→second implicit mapping item."
  logInfo "Both open original outer routes,key identity/source,tab validation,physical saved-key mapping row and current value park are PRODUCED."
  logInfo "Shared finite operational-history induction retains explicit,implicit,proper/empty sequence transitions;no depth/step bound;physical constructors only."
  logInfo "Eight root/nested compact/landed plain/quoted executions USE shared induction and derive all3 exact scoped original-root R2 packets,then ancestor colon/value returns."
  logInfo "Original broad implicitContinue ban/P171 control/native admission unchanged;all nonstandard Boolean claims replayed."
  logInfo "Local candidate only;not all-phase coverage or independent qualification;all3 GLOBAL R2/B/BF/ScanTraceGap OPEN;retirements0."
