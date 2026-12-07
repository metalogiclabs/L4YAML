import SequenceCycleExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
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
  let pureRoots := #[``sequence_prepend_fills,``SeqSlotPair.following_dash,
    ``SeqTraceRetain.following_dash,``actual_sequence_continuation_layout]
  let producedRoots := #[``CompletedTraceOrigins.actual_sequence_continue]
  let actualRoots := #[``SequenceCycleExecuted.produced1,``SequenceCycleExecuted.completed1,
    ``SequenceCycleExecuted.produced2,``SequenceCycleExecuted.completed2,
    ``SequenceCycleExecuted.finalFamily,``SequenceCycleExecuted.strictPending,
    ``SequenceCycleExecuted.strictCompleted,``SequenceCycleExecuted.connected]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do
    throwError "Original forbidden-construction positive control lost"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in pureRoots ++ producedRoots ++ actualRoots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original sequence continuation"
    if pureRoots.contains root then
      unless axioms.all standard.contains do throwError "Sequence continuation standard profile exceeded: {root}: {axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Sequence continuation Boolean admission failed: {root}: {claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Sequence continuation constructs forbidden bare append: {root}"
    logInfo m!"Sequence-continuation profile PASS: {root}; raw={axioms.size}; replay={replay}/{replay}; fresh={fresh}; cached={usedCache}"
  logInfo m!"Sequence-continuation admissions:unique={unique};admissions={admissions};cached={cached}"
  let info ← getConstInfo ``CompletedTraceOrigins.actual_sequence_continue
  let mut ty := info.type
  while let .forallE _ binder body _ := ty do
    for forbidden in #[``Owner,``TraceOwner,``SeqSlotPair,``SeqTraceRetain,
        ``SequenceTraceOrigins,``SIndent,``SSLComments,``TBlockIndented,``SBlockIndented,
        ``TDepth0,``TLYamlStream,``True,``Nat.sub] do
      if binder.getUsedConstantsAsSet.contains forbidden then
        throwError "Sequence continuation caller after-source/layout/owner escape: {forbidden}"
    ty := body
  for root in #[``SequenceCycleExecuted.produced2,``SequenceCycleExecuted.completed2,
      ``SequenceCycleExecuted.strictPending,``SequenceCycleExecuted.strictCompleted,
      ``SequenceCycleExecuted.connected] do
    let used ← dependencyClosure root
    for required in #[``CompletedTraceOrigins.actual_sequence_continue,``SeqSlotPair.following_dash,
        ``SeqTraceRetain.following_dash,``sequence_prepend_fills,``actual_sequence_continuation_layout,
        ``SequenceCycleExecuted.produced1,``SequenceTraceOrigins.actual_leaf_live,
        ``QuestionTraceOrigins.actual_dash,``QuestionTraceOrigins.actual_question_push] do
      unless used.contains required do throwError "Disconnected repeated sequence cycle: {root}: {required}"
    for forbidden in #[``FrozenRootQuestion,``RebuiltQuestionFlow,`RebuiltNestedFixture.closedOwner,
        `RebuiltNestedFixture.originalOwnerAfterValue,`TracePrefixFixture.separated] do
      if used.contains forbidden then throwError "Semantic fixture substituted: {root}: {forbidden}"
  let cycle ← dependencyClosure ``SequenceCycleExecuted.connected
  for required in #[``SequenceCycleExecuted.produced2,``SequenceCycleExecuted.completed2,
      ``SequenceCycleExecuted.marksAfterTwo,``SequenceCycleExecuted.marksAfterThree,
      ``SequenceCycleExecuted.accepted,``CompletedTraceOrigins.owner_family] do
    unless cycle.contains required do throwError "Second cycle or actual current coupling lost: {required}"
  logInfo "SAME original paired arbitrary-tail source and recursive S/T ancestors survive TWO real following-dash/item cycles; nested marks[0,2] and mapping-kind sequence roles are exercised."
  logInfo "Exact pendingBlock.h_kslot and pendingBlockContent.h_kslot payloads are produced for these reachable sequence phases; no caller after-owner/source/layout."
  logInfo "Generic prefix law allows arbitrary item events. Actual proper leaf cycles are silent; no effectful-reader production claim."
  logInfo "All3 global R2 roots,universal all-phase ownership/B/BF andremaining ScanTraceGap OPEN;universal retirements0."
