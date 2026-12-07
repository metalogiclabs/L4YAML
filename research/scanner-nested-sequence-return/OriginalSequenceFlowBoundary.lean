import OriginalSequenceFlowExecuted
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
  let pure := #[``OriginalSequencePending.freeze,``FrozenOriginalSequence.restrict,``FrozenOriginalSequence.transport,
    ``FrozenOriginalSequence.flow_step,``FrozenOriginalSequence.flow_path]
  let roots := pure ++ #[``proper_sequence_flow_separation,``OriginalSequencePending.actual_flow_source,
    ``OriginalSequenceFlowExecuted.original,``OriginalSequenceFlowExecuted.surface,
    ``OriginalSequenceFlowExecuted.opening,``OriginalSequenceFlowExecuted.path,``OriginalSequenceFlowExecuted.closed]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Original forbidden-construction control lost"
  let mut ty := (← getConstInfo ``OriginalSequencePending.actual_flow_source).type
  while let .forallE _ binder body _ := ty do
    for forbidden in #[``Owner,``TraceOwner,``FrozenOriginalSequence,``SeqSlotPair,``SeqTraceRetain,
        ``MapSourcePair,``MapTraceRetain,``FlowAt,``FlowInv,``FlowRoute,``MapOpening,``SSeparate,
        ``KeyFrames,``TResumeFrames,``TFlowContent,``TLYamlStream,``True] do
      if binder.getUsedConstantsAsSet.contains forbidden then throwError "Caller after-flow/source/opening/route escape:{forbidden}"
    ty := body
  let producer ← dependencyClosure ``OriginalSequencePending.actual_flow_source
  for required in #[``proper_sequence_flow_separation,``OriginalSequencePending.original_source,
      ``OriginalSequencePending.freeze,``FrozenOriginalSequence.restrict,``FlowAt.open_from_route,
      ``preprocess_indents_at_or_right,``L4YAML.Proofs.RegisterWitness.preprocess_markedCols,
      ``SeqSlotPair.reindex,``SeqTraceRetain.reindex,``sequenceFramePath_reindex,
      ``SeqSlotPair.trace,``actual_scalar_key_layout] do
    unless producer.contains required do throwError "Actual same-source/open flow production disconnected:{required}"
  let actual ← dependencyClosure ``OriginalSequenceFlowExecuted.closed
  for required in #[``OriginalSequencePending.actual_flow_source,``FrozenOriginalSequence.flow_path,
      ``FlowAt.step,``seed_question_trace_origins,``QuestionTraceOrigins.actual_dash,
      ``SequenceTraceOrigins.original_frames_at,``OriginalSequenceFlowExecuted.flags,
      ``ImplicitFlowEventBoundary.observed] do
    unless actual.contains required do throwError "Actual original flow open/close/event-delta execution disconnected:{required}"
  for forbidden in #[`RebuiltNestedFixture.closedOwner,`OriginalFlowExecuted.produced,
      ``FrozenRootQuestion,``RebuiltQuestionFlow,`ProducedImplicitKeyFixture.actualKey] do
    if actual.contains forbidden then throwError "Foreign semantic fixture substituted:{forbidden}"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  let mut standardOnly : Nat := 0
  for root in roots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original sequence flow opening"
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Frozen original standard profile exceeded:{root}:{axioms}"
    if axioms.all standard.contains then standardOnly := standardOnly+1
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Original sequence flow Boolean replay failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Original sequence flow constructs forbidden bare append:{root}"
    logInfo m!"Original-sequence-flow profile PASS:{root};raw={axioms.size};replay={replay}/{replay};fresh={fresh};cached={usedCache}"
  logInfo m!"Original-sequence-flow admissions:roots={roots.size};standardOnly={standardOnly};unique={unique};admissions={admissions};cached={cached}"
  logInfo "Actual pending sequence→flow open PRODUCES SAME original root/slot/sources and BOTH open return paths,located separation/flow layout and live FlowAt."
  logInfo "No caller after source/owner,layout,separation,route,universal under-run ban or explicit-key-column bound."
  logInfo "Real anchored [&a a] execution USES the producer and arbitrary actual first-close transport;Depth0 and nonempty event delta both produced."
  logInfo "Before-key prefix and newly read key events remain distinct;positive implicit colon/value/ancestor thaw still OPEN."
  logInfo "Local candidate;original broad ban/P171/Boolean policy unchanged;all3 GLOBAL R2/B/BF/ScanTraceGap OPEN;retirements0."
