import ActualSequenceExecuted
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
  let standards := #[``SeqSlotPair.reindex,``SeqSlotPair.preprocess,``SeqSlotPair.content,
    ``SeqSlotPair.pending_block_pack,``SeqSlotPair.pending_content_pack,
    ``SeqOpening.parent_le_child,``SeqOpening.embed,``SeqOpening.trace_embed,
    ``ParentSlotPair.sequence_source,``actual_dash_layout,``SeqOpening.of_actual_dash_layout,
    ``scanBlockEntry_existing_row,``scanBlockEntry_mapping_row,
    ``MappingSourcePairs.scanBlockEntry,``ParentSlotPair.scanBlockEntry,
    ``QuestionSequenceProduced.pending_block_pack,``QuestionSequenceProduced.floor,
    ``CompletedSequenceProduced.pending_content_pack]
  let producers := #[``QuestionSourcePairs.actual_dash,``SeqSlotPair.content_leaf,
    ``QuestionSequenceProduced.actual_leaf,``actual_leaf_silent,``QuestionSequenceProduced.actual_leaf_live]
  let actual := #[``ActualSequenceExecuted.produced,``ActualSequenceExecuted.completed,``ActualSequenceExecuted.strictPendingBlock,
    ``ActualSequenceExecuted.strictPendingContent,``ActualSequenceExecuted.connected]
  let env ← getEnv
  for root in producers do
    if let some info := env.find? root then
      let mut ty := info.type
      while let .forallE _ binder body _ := ty do
        for forbidden in (if #[``QuestionSourcePairs.actual_dash,``QuestionSequenceProduced.actual_leaf,
            ``QuestionSequenceProduced.actual_leaf_live].contains root then
            #[``ParentSlotPair,``SeqSlotPair,``SeqOpening,``MapSource,``SSeparate,``SBlockIndented,
              ``TBlockIndented,``TFlowContent,``TLYamlStream,``True] else
            #[``SBlockIndented,``TBlockIndented,``TFlowContent,``TLYamlStream,``True]) do
          if binder.getUsedConstantsAsSet.contains forbidden then
            throwError "Caller completed item/after-source/opening escape: {root}: {forbidden}"
        ty := body
  for root in standards ++ producers ++ actual do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in paired sequence"
    if standards.contains root then
      unless axioms.all standard.contains do throwError "Sequence generic exceeded standard foundations: {root}: {axioms}"
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Paired-sequence Boolean replay failed: {root}: {claim}"
        replays := replays+1
    let used ← dependencyClosure root
    for forbidden in #[`SequenceR2Fixture.rootProduced,`SequenceR2Fixture.dashSource,
        `SequenceR2Fixture.sourceAfterValue,`SequenceR2Fixture.strictPendingBlock,`SequenceR2Fixture.strictPendingContent,
        `RebuiltNestedFixture.rootProduced,`RebuiltNestedFixture.nestedProduced,`RebuiltNestedFixture.typedOpening,
        `ImplicitKeyOpeningFixture.futureSequence,`AlignedFlowOpeningFixture.actualContent,`TracePrefixFixture.separated] do
      if used.contains forbidden then throwError "Old source/item/geometry oracle: {root}: {forbidden}"
    let built ← constructionClosure root
    let badArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    let control ← constructionClosure ``P171.traceOf_folded
    unless control.contains badArm do throwError "Bare-append positive control failed"
    if built.contains badArm then throwError "Paired sequence uses bare-document append"
    logInfo m!"Paired-sequence source/production profile PASS: {root}; raw={axioms.size}; replay={replays}/{replays}"
  for root in #[``QuestionSourcePairs.actual_dash,``ActualSequenceExecuted.produced,``ActualSequenceExecuted.connected] do
    let used ← dependencyClosure root
    for required in #[``QuestionSourcePairs.parent,``actual_dash_layout,``SeqOpening.of_actual_dash_layout,
        ``preprocess_indents_at_or_right,``ParentSlotPair.scanBlockEntry,``MappingSourcePairs.scanBlockEntry,
        ``ParentSlotPair.sequence_source,``SeqOpening.trace_embed,
        ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode.dash_step] do
      unless used.contains required do throwError "Disconnected actual dash source/park: {root}: {required}"
  for root in #[``QuestionSequenceProduced.actual_leaf_live,``ActualSequenceExecuted.completed,
      ``ActualSequenceExecuted.strictPendingContent,``ActualSequenceExecuted.connected] do
    let used ← dependencyClosure root
    for required in #[``QuestionSequenceProduced.floor,``QuestionSequenceProduced.actual_leaf,
        ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode.content_sep_of_preprocess,
        ``L4YAML.Proofs.StreamAccum.slotGateAt_of_offerPred,``actual_leaf_silent,
        ``L4YAML.Proofs.StreamAccum.contentArm_of_dispatch,``ContentBridge.accum_step_content_trace_out,
        ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode.pendingBlockContent] do
      unless used.contains required do throwError "Disconnected real leaf separation/floor/item/original source/live T coupling: {root}: {required}"
  let used ← dependencyClosure ``ActualSequenceExecuted.connected
  for required in #[``ActualSequenceExecuted.rootStep,``ActualSequenceExecuted.dashStep,``ActualSequenceExecuted.contentStep,
      ``SeqSlotPair.content_leaf,``ContentBridge.content_leaf_at,``SeqSlotPair.content,
      ``SeqSlotPair.pending_block_pack,``SeqSlotPair.pending_content_pack,
      ``SeqSlot.pending_block_pack,``SeqSlot.pending_content_pack,``ActualSequenceExecuted.mappingRole,
      ``ActualSequenceExecuted.marked,``ActualSequenceExecuted.valueMarked,
      ``ActualSequenceExecuted.completed,``QuestionSequenceProduced.actual_leaf_live] do
    unless used.contains required do throwError "Disconnected real item, two return payloads or nonempty original mark: {required}"
  logInfo "Current paired question + real dash walk/block/dispatch at or right of top PRODUCES parent, selected row, compact/landed geometry, original S/T sequence item-and-tail context, all map contexts and live T park."
  logInfo "Both compact sequence-row and equal-column mapping-row executions produce both exact sequence return payloads for surviving mark[0], with actual scalar reader and arbitrary remaining S/T sequence tails."
  logInfo "Question-to-dash and proper plain/quoted item source/live phase productions are paid within their universal branches. Other source phases/all-phase B/BF and all3 global R2 roots/ScanTraceGap remain OPEN; zero universal retirements."
