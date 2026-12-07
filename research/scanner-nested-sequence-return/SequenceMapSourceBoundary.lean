import OriginalSequenceQuestion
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
  let pureRoots := #[``MapOpening.traceSeqEmbed,``SeqSlotPair.map_child_source,``SeqTraceRetain.map,
    ``SeqSlotPair.scanKey,``SeqTraceRetain.scanKey]
  let producedRoots := #[``paired_sequence_question_push,``OriginalSequencePending.actual_question]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Original forbidden-construction control lost"
  for root in pureRoots ++ producedRoots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in sequence mapping source producer"
    if pureRoots.contains root then
      unless axioms.all standard.contains do throwError "Sequence-map standard profile exceeded:{root}:{axioms}"
    let mut replay : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Sequence-map Boolean admission failed:{root}:{claim}"
        replay := replay+1
    if (← constructionClosure root).contains bad then throwError "Sequence-map source constructs forbidden bare append:{root}"
    logInfo m!"Sequence-map source profile PASS:{root};raw={axioms.size};replay={replay}/{replay}"
  let root := ``OriginalSequencePending.actual_question
  let mut ty := (← getConstInfo root).type
  while let .forallE _ binder body _ := ty do
    for forbidden in #[``Owner,``TraceOwner,``MapOpening,``ParentSlotPair,``SeqSlotPair,``SeqTraceRetain,
        ``MapSourcePair,``MapTraceRetain,``SBlockIndented,``TBlockIndented,``TLYamlStream,``True] do
      if binder.getUsedConstantsAsSet.contains forbidden then throwError "Actual sequence '?' caller after-owner/source/opening escape:{forbidden}"
    ty := body
  let used ← dependencyClosure root
  for required in #[``MapSource.of_sequence,``MapOpening.seqEmbed,``MapOpening.traceSeqEmbed,
      ``SeqSlotPair.map_child_source,``SeqTraceRetain.map,``SeqSlotPair.scanKey,``SeqTraceRetain.scanKey,
      ``OriginalSequencePending.original_source,``MapOpening.of_actual_question_layout,
      ``paired_sequence_question_push,``question_step_from_history] do
    unless used.contains required do throwError "Disconnected shared original sequence→map source:{required}"
  logInfo "Actual proper '?' from ANY established original pending sequence produces new paired map source,OWN original question and recursive trace provenance."
  logInfo "Mapping-kind sequence roles and arbitrary prior/events prefixes retained;actual source/opening/row/park produced,no after-semantic premise."
  logInfo "Existing qualified surface MapSource.of_sequence reused;five trace/original transport laws standard-only."
  logInfo "No concrete mixed execution replay or outer sequence resumption theorem yet;not independent qualification or total B."
  logInfo "All3 GLOBAL R2/B/BF/remaining ScanTraceGap OPEN;universal retirements0."
