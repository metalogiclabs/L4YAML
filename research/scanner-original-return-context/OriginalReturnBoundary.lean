import TraceOriginsExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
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
  let pure := #[``CompletedSequenceProduced.original_owners,``Owner.own_value_line,
    ``CompletedSequenceProduced.all_value_lines,``TraceRetain.restrict,``MapTraceRetain.root,
    ``MapTraceRetain.question,``ParentTraceRetain.map,``ParentTraceRetain.sequence,
    ``TraceOwner.colon_return,``TraceOwner.value_parent,``ParentTraceRetain.reindex,``ParentTraceRetain.preprocess,
    ``ParentTraceRetain.scanKey,``ParentTraceRetain.scanBlockEntry,
    ``SeqTraceRetain.reindex,``SeqTraceRetain.preprocess,``SeqTraceRetain.content,
    ``QuestionTraceOrigins.parent,``SequenceTraceOrigins.floor,``CompletedTraceOrigins.original_owners]
  let producers := #[``seed_question_original_domain,``seed_question_original_trace_parent,``seed_question_trace_origins,
    ``QuestionTraceOrigins.actual_question_push,``QuestionTraceOrigins.actual_dash,
    ``SequenceTraceOrigins.actual_leaf,``SequenceTraceOrigins.actual_leaf_live]
  let executed := #[``TraceOriginsExecuted.rootOrigins,``TraceOriginsExecuted.activeOrigins,
    ``TraceOriginsExecuted.dashOrigins,``TraceOriginsExecuted.completed,``TraceOriginsExecuted.ownerReturns,``TraceOriginsExecuted.connected]
  let env ← getEnv
  for root in #[``seed_question_trace_origins,``QuestionTraceOrigins.actual_question_push,
      ``QuestionTraceOrigins.actual_dash,``SequenceTraceOrigins.actual_leaf,``SequenceTraceOrigins.actual_leaf_live] do
    if let some info := env.find? root then
      let mut ty := info.type
      while let .forallE _ binder body _ := ty do
        for forbidden in #[``TraceRetain,``TraceOwner,``MapTraceRetain,``ParentTraceRetain,``SeqTraceRetain,
            ``MapSourcePair,``ParentSlotPair,``SeqSlotPair,``MapOpening,``SeqOpening,``L4YAML.Surface.SSeparate,
            ``L4YAML.Surface.SBlockIndented,``TBlockIndented,``TLYamlStream,``True] do
          if binder.getUsedConstantsAsSet.contains forbidden then throwError "Caller semantic source/owner/opening escape: {root}: {forbidden}"
        ty := body
  for root in pure ++ producers ++ executed do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original return"
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Original return exceeded standard foundations: {root}: {axioms}"
    let mut replay : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Original return replay failed: {root}: {claim}"
        replay := replay+1
    let built ← constructionClosure root
    let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Bare-append positive control failed"
    if built.contains bad then throwError "Original return constructs bare append: {root}"
    logInfo m!"Original-return profile PASS: {root}; raw={axioms.size}; replay={replay}/{replay}"
  let produced ← dependencyClosure ``seed_question_original_trace_parent
  for required in #[``seed_question_phase,``seed_question_original_domain,``QuestionSourcePairs.parent,
      ``MapTraceRetain.root,``MapTraceRetain.question] do
    unless produced.contains required do throwError "Disconnected actual seed ownership: {required}"
  for root in #[``TraceOriginsExecuted.ownerReturns,``TraceOriginsExecuted.connected] do
    let used ← dependencyClosure root
    for required in #[``seed_question_trace_origins,``QuestionTraceOrigins.actual_question_push,
        ``QuestionTraceOrigins.actual_dash,``SequenceTraceOrigins.actual_leaf_live,``SequenceTraceOrigins.actual_leaf,
        ``ParentTraceRetain.scanKey,``ParentTraceRetain.scanBlockEntry,``ParentTraceRetain.map,``ParentTraceRetain.sequence,
        ``SeqTraceRetain.preprocess,``SeqTraceRetain.content,``CompletedTraceOrigins.original_owners,
        ``TraceOwner.colon_return,``TraceOwner.value_parent,``Owner.own_value_line,``L4YAML.Proofs.Serialization.TraceOf.ContentBridge.content_leaf_at,
        ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode.dash_step] do
      unless used.contains required do throwError "Disconnected actual origin production/preservation/return: {root}: {required}"
    for forbidden in #[`RebuiltNestedFixture.rootProduced,`RebuiltNestedFixture.nestedProduced,
        `RebuiltNestedFixture.closedOwner,`SequenceR2Fixture.rootProduced,`SequenceR2Fixture.dashSource,
        `SequenceR2Fixture.sourceAfterValue,`TracePrefixFixture.separated] do
      if used.contains forbidden then throwError "Old original-owner/source fixture: {root}: {forbidden}"
  let connected ← dependencyClosure ``TraceOriginsExecuted.connected
  for required in #[``TraceOriginsExecuted.rootStep,``TraceOriginsExecuted.innerStep,``TraceOriginsExecuted.dashStep,
      ``TraceOriginsExecuted.contentStep,``TraceOriginsExecuted.marked,``TraceOriginsExecuted.accepted] do
    unless connected.contains required do throwError "Disconnected execution/nonempty owner domain: {required}"
  let afterValue ← dependencyClosure ``TraceOwner.value_parent
  unless afterValue.contains ``TraceOwner do throwError "After-value ancestry lost original retained owner"
  logInfo "Recursive original trace owner keeps ancestor-source callback through own selection; value_parent produces older-owner continuation after value completion with strict column descent."
  logInfo "Actual seed -> deeper question -> dash -> proper plain/quoted item PRODUCES and preserves original trace-return provenance; completed source yields EVERY original S/T owner and both S/T value-return packets. Nested actual controls retain markedCols[0,2]."
  logInfo "Current strong-phase branches only: same-row/dedented question, arbitrary sequence continuation/property/flow/finished phases and universal B/BF/three R2 roots/ScanTraceGap remain OPEN; zero universal retirements."
