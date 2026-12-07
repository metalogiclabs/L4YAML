import OriginalFlowExecuted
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
  let pureRoots := #[``FrozenOriginalQuestion.transport,``FrozenOriginalQuestion.flow_step,
    ``FrozenOriginalQuestion.floor,``FrozenOriginalQuestion.of_current,
    ``flow_close_original_rows,``original_question_flow_separation]
  let producedRoots := #[``OriginalQuestionFlow.step,``OriginalQuestionFlow.close,``OriginalQuestionFlow.close_path,
    ``OriginalQuestionFlow.accepted_close,``QuestionTraceOrigins.actual_flow_open,``OriginalQuestionFlow.accepted_value_pack]
  let actualRoots := #[``OriginalFlowExecuted.produced,``OriginalFlowExecuted.connected,``OriginalFlowExecuted.strictPack]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do
    throwError "Original bare-append construction control lost"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in pureRoots ++ producedRoots ++ actualRoots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original flow"
    if pureRoots.contains root then
      unless axioms.all standard.contains do throwError "Original-flow standard profile exceeded: {root}: {axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Original-flow Boolean admission failed: {root}: {claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Original flow constructs forbidden bare append: {root}"
    logInfo m!"Original-flow profile PASS: {root}; raw={axioms.size}; replay={replay}/{replay}; fresh={fresh}; cached={usedCache}"
  logInfo m!"Original-flow admissions:unique={unique};admissions={admissions};cached={cached}"
  for root in producedRoots ++ actualRoots do
    let used ← dependencyClosure root
    for required in #[``ParentTraceRetain,``TraceRetain,``TraceOwner,``TraceOwner.surface,
        ``FlowAt.step,``L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow] do
      -- Opening produces the frozen certificate; closure consumes it.
      if root != ``QuestionTraceOrigins.actual_flow_open && root != ``OriginalFlowExecuted.produced &&
          root != ``OriginalQuestionFlow.step then
        unless used.contains required do throwError "Disconnected original flow source: {root}: {required}"
    for forbidden in #[``FrozenRootQuestion,``RebuiltQuestionFlow,
        `RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.originalOwnerAfterValue,
        `TracePrefixFixture.separated,`SequenceR2Fixture.rootProduced,`SequenceR2Fixture.sourceAfterValue] do
      if used.contains forbidden then throwError "Legacy nil-history or semantic fixture substituted: {root}: {forbidden}"
  for root in #[``OriginalFlowExecuted.produced,``OriginalFlowExecuted.connected,``OriginalFlowExecuted.strictPack] do
    let used ← dependencyClosure root
    for required in #[``QuestionTraceOrigins.actual_flow_open,``original_question_flow_separation,
        ``FrozenOriginalQuestion.of_current,``FrozenOriginalQuestion.transport,``FlowAt.open_from_route] do
      unless used.contains required do throwError "Actual opening disconnected: {root}: {required}"
  let used ← dependencyClosure ``OriginalFlowExecuted.connected
  for required in #[``OriginalQuestionFlow.accepted_close,``OriginalQuestionFlow.close_path,
      ``OriginalQuestionFlow.close,``OriginalFlowExecuted.originalMarks,``OriginalFlowExecuted.accepted,
      ``flow_close_original_rows,``RunReceipt.first_flow_close] do
    unless used.contains required do throwError "Actual nonempty flow return disconnected: {required}"
  for root in #[``QuestionTraceOrigins.actual_flow_open] do
    let info ← getConstInfo root
    let mut ty := info.type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``ParentTraceRetain,``ParentSlotPair,``SSeparate,
          ``FrozenOriginalQuestion,``OriginalQuestionFlow,``FlowAt,``FlowRoute,``OpenFacts,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Caller after-owner/layout/route escape: {forbidden}"
      ty := body
  logInfo "Actual question open produces frozen original S/T ancestry and exact flow route; every interior step/first close preserves it."
  logInfo "Four actual event-bearing flow keys certify every original mark,including nonempty proper ancestors; no nil-history or caller key/owner/layout."
  let strict ← dependencyClosure ``OriginalFlowExecuted.strictPack
  unless strict.contains ``Owner.own_value_line && strict.contains ``OriginalQuestionFlow.accepted_value_pack do
    throwError "Strict flow-return value pack disconnected"
  logInfo "Exact closeThenBlock.h_vpack payload is produced on the actual accepted flow return; no PackAlt."
  logInfo "All3 global R2 roots,universal all-phase B/BF andremaining ScanTraceGap OPEN; universal retirements0."
