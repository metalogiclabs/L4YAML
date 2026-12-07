import SequenceMapQuestionExecuted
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
  let pureRoots := #[``MapOpening.sequence_item,``MapOpening.trace_sequence_item,
    ``MapOpening.sequence_frames,``MapOpening.trace_sequence_frames,``MapOpening.traceSeqEmbed,
    ``SeqSlotPair.map_child_source,``SeqTraceRetain.map,``SeqSlotPair.scanKey,``SeqTraceRetain.scanKey,
    ``QuestionTraceAt.to_origins,``OriginalSequenceMapPending.question_origins]
  let producedRoots := #[``paired_sequence_question_push_at,``paired_sequence_question_push,
    ``OriginalSequencePending.actual_question,``OriginalSequencePending.actual_question_frames]
  let actualRoots := #[``SequenceMapQuestionExecuted.produced,``SequenceMapQuestionExecuted.currentQuestion,
    ``SequenceMapQuestionExecuted.connected]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Original forbidden construction control lost"
  for name in #[``QuestionTraceAt.mk,``OriginalSequenceMapPending.mk] do
    let shape := (← getConstInfo name).type.getUsedConstantsAsSet
    if shape.contains ``True then throwError "True escape in indexed mapping focus"
  let shape := (← getConstInfo ``OriginalSequenceMapPending.mk).type.getUsedConstantsAsSet
  for required in #[``SeqSlotPair,``SeqTraceRetain,``QuestionTraceAt,``KeyFrames,``TResumeFrames,
      ``sequenceFramePath,``Fin,``ScannerState.indents,``L4YAML.Proofs.RegisterWitness.markedCols] do
    unless shape.contains required do throwError "Original/new-owner/actual-frame route link lost:{required}"
  if shape.contains ``SequenceTraceOrigins then throwError "Independent current sequence source substituted"
  for root in #[``MapOpening.sequence_frames,``MapOpening.trace_sequence_frames] do
    let constructed ← constructionClosure root
    for forbidden in #[``KeyFrames.close,``TResumeFrames.close] do
      if constructed.contains forbidden then throwError "Open outer route prematurely closes tails:{root}:{forbidden}"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in pureRoots ++ producedRoots ++ actualRoots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original mapping frame source"
    if pureRoots.contains root then
      unless axioms.all standard.contains do throwError "Mapping-frame standard profile exceeded:{root}:{axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Mapping-frame Boolean admission failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Original mapping frame constructs forbidden bare append:{root}"
    logInfo m!"Mapping-frame profile PASS:{root};raw={axioms.size};replay={replay}/{replay};fresh={fresh};cached={usedCache}"
  logInfo m!"Mapping-frame admissions:unique={unique};admissions={admissions};cached={cached}"
  for root in #[``OriginalSequencePending.actual_question,``OriginalSequencePending.actual_question_frames] do
    let mut ty := (← getConstInfo root).type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``MapOpening,``ParentSlotPair,``SeqSlotPair,``SeqTraceRetain,
          ``MapSourcePair,``MapTraceRetain,``QuestionTraceAt,``OriginalSequenceMapPending,
          ``SBlockIndented,``TBlockIndented,``TLYamlStream,``KeyFrames,``TResumeFrames,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Actual mapping focus caller after-semantic escape:{root}:{forbidden}"
      ty := body
  for root in #[``OriginalSequencePending.actual_question_frames,``SequenceMapQuestionExecuted.produced,
      ``SequenceMapQuestionExecuted.currentQuestion,``SequenceMapQuestionExecuted.connected] do
    let used ← dependencyClosure root
    for required in #[``paired_sequence_question_push_at,``MapSource.of_sequence,
        ``MapOpening.traceSeqEmbed,``SeqSlotPair.map_child_source,``SeqTraceRetain.map,
        ``SeqSlotPair.scanKey,``SeqTraceRetain.scanKey,``MapOpening.of_actual_question_layout,
        ``OriginalSequencePending.original_source,``MapOpening.sequence_frames,``MapOpening.trace_sequence_frames,
        ``sequenceFramePath_push,``L4YAML.Proofs.RegisterWitness.scanKey_markedCols] do
      unless used.contains required do throwError "Disconnected original root/new-map/open-tail production:{root}:{required}"
    for forbidden in #[`OriginalFramesExecuted.connectedRoot,`OriginalFramesExecuted.finalFamily,
        `CommonFamilyExecuted.closedFamily,`RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.originalOwnerAfterValue,
        ``FrozenRootQuestion,``RebuiltQuestionFlow] do
      if used.contains forbidden then throwError "Semantic original owner fixture substituted:{root}:{forbidden}"
  let connected ← dependencyClosure ``SequenceMapQuestionExecuted.connected
  for required in #[``SequenceMapQuestionExecuted.newMark,``SequenceMapQuestionExecuted.questionFlags,
      ``SequenceMapQuestionExecuted.accepted,``OriginalSequenceMapPending.question_origins] do
    unless connected.contains required do throwError "Actual higher marked owner or original current focus disconnected:{required}"
  logInfo "ONE original root,new original mapping key and BOTH OPEN outer routes survive actual proper '?' from a pending sequence at arbitrary finite depth."
  logInfo "Question/child remain explicit indices;actual marked domain is old root owners OR new child;all other outer rows retain actual sequence kind."
  logInfo "Four real root/nested compact/landed mappings USE this same producer;new actual owner marks ABOVE original sequence root."
  logInfo "Outer route composition explicitly forbids KeyFrames.close/TResumeFrames.close;all future outer tails remain open."
  logInfo "Key reader,value completion and actual outer sequence resumption still OPEN;not total coverage or independent qualification."
  logInfo "All3 GLOBAL R2/B/BF/remaining ScanTraceGap OPEN;universal retirements0."
