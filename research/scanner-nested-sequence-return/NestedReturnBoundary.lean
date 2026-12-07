import NestedReturnExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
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
  let pureRoots := #[``SequenceItemOpening.context,``SequenceItemContext.following_dash,
    ``SequenceItemContext.reindex,``SequenceItemContext.completed,
    ``SequenceItemContext.child_source,``SequenceItemContext.child_retained,
    ``unwind_original_row,``preprocess_original_row,``original_row_top,``preprocess_original_top,
    ``NestedSequenceCompletedOrigins.inner]
  let producedRoots := #[``SequenceTraceOrigins.actual_nested_dash,``SequenceTraceOrigins.actual_leaf_at,
    ``NestedSequenceOrigins.actual_leaf,``NestedSequenceCompletedOrigins.actual_inner_dash,
    ``NestedSequenceCompletedOrigins.actual_enclosing_dash]
  let actualRoots := #[``NestedReturnExecuted.nestedStarted,``NestedReturnExecuted.innerCompleted1,
    ``NestedReturnExecuted.innerContinued,``NestedReturnExecuted.innerCompleted2,
    ``NestedReturnExecuted.originalParentColumn,``NestedReturnExecuted.produced,
    ``NestedReturnExecuted.completed,``NestedReturnExecuted.finalFamily,
    ``NestedReturnExecuted.strictPending,``NestedReturnExecuted.strictCompleted,``NestedReturnExecuted.connected]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do
    throwError "Original forbidden-construction positive control lost"
  for name in #[``NestedSequenceOrigins.mk,``NestedSequenceCompletedOrigins.mk] do
    let shape := (← getConstInfo name).type.getUsedConstantsAsSet
    for required in #[``SequenceItemContext,``SeqSlotPair,``SeqTraceRetain,``Fin,
        ``ScannerState.indents] do
      unless shape.contains required do throwError "Original linked actual-row sequence role lost:{name}:{required}"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in pureRoots ++ producedRoots ++ actualRoots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in nested sequence return"
    if pureRoots.contains root then
      unless axioms.all standard.contains do throwError "Nested sequence standard profile exceeded:{root}:{axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Nested sequence Boolean admission failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Nested return constructs forbidden bare append:{root}"
    logInfo m!"Nested-return profile PASS: {root}; raw={axioms.size}; replay={replay}/{replay}; fresh={fresh}; cached={usedCache}"
  logInfo m!"Nested-return admissions:unique={unique};admissions={admissions};cached={cached}"
  for root in producedRoots do
    let info ← getConstInfo root
    let mut ty := info.type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``SequenceItemContext,``SeqSlotPair,``SeqTraceRetain,
          ``SIndent,``SSLComments,``TBlockIndented,``SBlockIndented,``TDepth0,``TLYamlStream,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then
          throwError "Nested sequence caller after-source/layout/owner escape:{root}:{forbidden}"
      ty := body
  for root in #[``NestedReturnExecuted.produced,``NestedReturnExecuted.completed,
      ``NestedReturnExecuted.finalFamily,``NestedReturnExecuted.strictPending,
      ``NestedReturnExecuted.strictCompleted,``NestedReturnExecuted.connected] do
    let used ← dependencyClosure root
    for required in #[``SequenceTraceOrigins.actual_nested_dash,``SequenceItemOpening.context,
        ``SequenceItemContext.child_source,``SequenceItemContext.child_retained,
        ``SequenceTraceOrigins.actual_leaf_at,``NestedSequenceOrigins.actual_leaf,
        ``NestedSequenceCompletedOrigins.actual_inner_dash,``SequenceItemContext.following_dash,
        ``CompletedTraceOrigins.actual_sequence_continue,``NestedSequenceCompletedOrigins.actual_enclosing_dash,
        ``SequenceItemContext.completed,``preprocess_original_top,``preprocess_original_row,``unwind_original_row,
        ``NestedReturnExecuted.innerCompleted1,``NestedReturnExecuted.innerCompleted2,
        ``NestedReturnExecuted.originalParentObservation,``NestedReturnExecuted.originalParentColumn] do
      unless used.contains required do throwError "Disconnected original enclosing-sequence return:{root}:{required}"
    for forbidden in #[``FrozenRootQuestion,``RebuiltQuestionFlow,`RebuiltNestedFixture.closedOwner,
        `RebuiltNestedFixture.originalOwnerAfterValue,`TracePrefixFixture.separated] do
      if used.contains forbidden then throwError "Semantic source/owner fixture substituted:{root}:{forbidden}"
  let connected ← dependencyClosure ``NestedReturnExecuted.connected
  for required in #[``CompletedTraceOrigins.owner_family,``NestedReturnExecuted.marked,``NestedReturnExecuted.accepted] do
    unless connected.contains required do throwError "Actual returned family/marks/acceptance disconnected:{required}"
  let pending ← dependencyClosure ``NestedReturnExecuted.strictPending
  unless pending.contains ``QuestionSequenceProduced.pending_block_pack do throwError "Exact pendingBlock.h_kslot consumer disconnected"
  let completed ← dependencyClosure ``NestedReturnExecuted.strictCompleted
  unless completed.contains ``SeqSlotPair.pending_content_pack do throwError "Exact pendingBlockContent.h_kslot consumer disconnected"
  logInfo "SAME original outer sequence role,recursive S/T ancestors and grammar context survive actual nested dash,two real inner items and their following dash,then real dedent and enclosing dash/item."
  logInfo "Original parent is indexed by an ACTUAL current row. Optional-array observation precedes kernel Fin conversion; native admission independence unchanged."
  logInfo "Both exact sequence R2 payloads and shared completed-owner family are produced on four root/nested compact/landed executions;marks[0]/[0,2]."
  logInfo "All3 global R2 roots,universal all-phase ownership/B/BF andremaining ScanTraceGap OPEN;universal retirements0."
