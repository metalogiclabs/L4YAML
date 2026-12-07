import SequenceMapKeyExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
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
  let pureRoots := #[``MappingKeyTraceAt.owner_family,``OriginalSequenceMapKeyCompleted.owner_family]
  let producedRoots := #[``actual_proper_block_leaf,``OriginalSequenceMapPending.actual_key]
  let actualRoots := #[``SequenceMapKeyExecuted.produced,``SequenceMapKeyExecuted.family,
    ``SequenceMapKeyExecuted.strictValue,``SequenceMapKeyExecuted.connected]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Original forbidden-construction control lost"
  let shape := (← getConstInfo ``OriginalSequenceMapKeyCompleted.mk).type.getUsedConstantsAsSet
  for required in #[``SeqSlotPair,``SeqTraceRetain,``MappingKeyTraceAt,``KeyFrames,``TResumeFrames,
      ``sequenceFramePath,``Fin,``ScannerState.indents,``L4YAML.Proofs.RegisterWitness.markedCols] do
    unless shape.contains required do throwError "Original root/new-key/open-route link lost:{required}"
  if shape.contains ``True then throwError "True escape in mapping key focus"
  let keyShape := (← getConstInfo ``MappingKeyTraceAt.mk).type.getUsedConstantsAsSet
  for required in #[``MapSourcePair,``MapTraceRetain,``ScannerSurfCorr,``GLit,``SBlockIndented,``TBlockIndented,
      ``DocBridge.TSLYamlStream,``TPendingNode] do
    unless keyShape.contains required do throwError "Actual original key/row/slot/live park linkage lost:{required}"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in pureRoots ++ producedRoots ++ actualRoots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original mapping key reader"
    if pureRoots.contains root then
      unless axioms.all standard.contains do throwError "Original mapping key standard profile exceeded:{root}:{axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Original mapping key Boolean admission failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Original mapping key constructs forbidden bare append:{root}"
    logInfo m!"Mapping-key profile PASS:{root};raw={axioms.size};replay={replay}/{replay};fresh={fresh};cached={usedCache}"
  logInfo m!"Mapping-key admissions:unique={unique};admissions={admissions};cached={cached}"
  for root in producedRoots do
    let mut ty := (← getConstInfo root).type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``MapOpening,``ParentSlotPair,``SeqSlotPair,``SeqTraceRetain,
          ``MapSourcePair,``MapTraceRetain,``MappingKeyTraceAt,``OriginalSequenceMapKeyCompleted,
          ``SBlockIndented,``TBlockIndented,``TLYamlStream,``KeyFrames,``TResumeFrames,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Actual key caller after-semantic escape:{root}:{forbidden}"
      ty := body
  for root in actualRoots do
    let used ← dependencyClosure root
    for required in #[``OriginalSequencePending.actual_question_frames,``OriginalSequenceMapPending.actual_key,
        ``actual_proper_block_leaf,``ContentBridge.content_leaf_at,``actual_leaf_silent,
        ``sequenceFramePath_reindex,``L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols] do
      unless used.contains required do throwError "Disconnected actual original root→new-key read:{root}:{required}"
    for forbidden in #[`OriginalFramesExecuted.connectedRoot,`OriginalFramesExecuted.finalFamily,
        `CommonFamilyExecuted.closedFamily,`RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.originalOwnerAfterValue,
        ``FrozenRootQuestion,``RebuiltQuestionFlow] do
      if used.contains forbidden then throwError "Semantic original-key fixture substituted:{root}:{forbidden}"
  for root in #[``SequenceMapKeyExecuted.family,``SequenceMapKeyExecuted.strictValue,``SequenceMapKeyExecuted.connected] do
    let used ← dependencyClosure root
    for required in #[``MappingKeyTraceAt.owner_family,``MapTraceRetain.question] do
      unless used.contains required do throwError "New map's OWN original owner not paid:{root}:{required}"
  let packet ← dependencyClosure ``SequenceMapKeyExecuted.strictValue
  for required in #[``TraceOwner.surface,``Owner.own_value_line] do
    unless packet.contains required do throwError "Exact closeThenBlock.h_vpack payload disconnected:{required}"
  let connected ← dependencyClosure ``SequenceMapKeyExecuted.connected
  for required in #[``SequenceMapKeyExecuted.newMark,``SequenceMapQuestionExecuted.accepted] do
    unless connected.contains required do throwError "Actual nonvacuous new owner/acceptance lost:{required}"
  logInfo "Actual proper key reader preserves SAME indexed original mapping key,original sequence root and BOTH open outer routes."
  logInfo "New OWN mapping owner and all surviving original ancestors are PRODUCED from actual key S/T reading and retained provenance."
  logInfo "Four real root/nested compact/landed chains USE the same producer;higher new marks remain live;exact closeThenBlock.h_vpack packet derives."
  logInfo "Actual colon/value completion and SAME outer sequence resumption still OPEN;not independent qualification or total B."
  logInfo "Original constructor ban/P171 positive control/native independence unchanged;all3 GLOBAL R2/B/BF/ScanTraceGap OPEN;retirements0."
