import EventfulOriginalPathR2
import EventfulOriginalPathReturn
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CursorSpan
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScanStrictCoupling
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
  let pure := #[``scanSeed_flowSync]
  let roots := pure++#[``OriginalSequencePending.actual_flow_value_from_path,
    ``EventfulOriginalPathExecuted.syncAt,``EventfulOriginalPathExecuted.park,
    ``EventfulOriginalPathExecuted.returnedOriginal,``EventfulOriginalPathExecuted.sameSlotChain,
    ``EventfulOriginalPathExecuted.family,``EventfulOriginalPathExecuted.strictPending,
    ``EventfulOriginalPathExecuted.strictCompleted,``EventfulOriginalPathExecuted.strictValue,
    ``EventfulOriginalPathReturn.first,``EventfulOriginalPathReturn.finalFamily,``EventfulOriginalPathReturn.connected]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Construction-ban control lost"
  let mut ty := (← getConstInfo ``OriginalSequencePending.actual_flow_value_from_path).type
  while let .forallE _ binder body _ := ty do
    for forbidden in #[``ScannerState.peekBack?,``Owner,``TraceOwner,``MapOpening,
        ``SeqSlotPair,``SeqTraceRetain,``MapSourcePair,``MapTraceRetain,``KeyFrames,``TResumeFrames,
        ``TImplicitKey,``SImplicitKey,``SBlockNode,``TBlockNode,``TLYamlStream,``True] do
      if binder.getUsedConstantsAsSet.contains forbidden then throwError "Actual original value public after-semantic/observed-back input:{forbidden}"
    ty := body
  let produced ← constructionClosure ``OriginalSequencePending.actual_flow_value_from_path
  for required in #[``OriginalSequencePending.actual_flow_value_park,``OriginalSequencePending.original_source,
      ``FlowClosePath.closing_back,``actual_flow_close_back,
      ``L4YAML.Proofs.FlowSync.FlowSync_preprocess,``L4YAML.Proofs.FlowSync.FlowSync_scanNextToken,
      ``FrozenOriginalSequence.flow_path,``MapOpening.trace_sequence_frames,``TPendingNode.colon_step] do
    unless produced.contains required do throwError "Actual original close/synchrony/key/value production disconnected:{required}"
  let connected ← constructionClosure ``EventfulOriginalPathReturn.connected
  for required in #[``OriginalSequencePending.actual_flow_value_from_path,
      ``EventfulOriginalPathExecuted.syncAt,``scanSeed_flowSync,
      ``OriginalSequenceImplicitValue.actual_value_return_with_key_events,
      ``EventfulOriginalPathExecuted.sameSlotChain,``CompletedOwnerFamily.actual_colon_value,
      ``EventfulOriginalAncestorReturn.marks,``EventfulOriginalAncestorReturn.finalMarks] do
    unless connected.contains required do throwError "Produced original cycle/ancestor path disconnected:{required}"
  for forbidden in #[``EventfulOriginalExecuted.park,``EventfulOriginalExecuted.firstPark,
      ``EventfulOriginalExecuted.returnedOriginal,``EventfulOriginalExecuted.sameSlotChain,
      ``EventfulOriginalExecuted.family] do
    if connected.contains forbidden then throwError "New produced-guard execution fell back to old observed-guard fixture:{forbidden}"
  for (packet,required) in #[( ``EventfulOriginalPathExecuted.strictPending,``OriginalSequencePending.pending_block_pack),
      (``EventfulOriginalPathExecuted.strictCompleted,``OriginalSequenceMapCompleted.pending_content_pack_root),
      (``EventfulOriginalPathExecuted.strictValue,``Owner.own_value_line)] do
    unless (← constructionClosure packet).contains required do throwError "Exact original R2 packet disconnected:{packet}:{required}"
  let old ← collectAxioms ``OriginalSequencePending.actual_flow_value_park
  let current ← collectAxioms ``OriginalSequencePending.actual_flow_value_from_path
  unless old.size==current.size && old.all current.contains do throwError "Producing physical guards changed live value assumption set"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in roots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in produced original eventful cycle"
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Actual seed synchrony gained nonstandard axiom:{root}:{axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Produced original eventful cycle Boolean replay failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Produced original path constructs forbidden bare append:{root}"
    logInfo m!"Produced original flow path PASS:{root};raw={axioms.size};replay={replay}/{replay};fresh={fresh};cached={usedCache}"
  logInfo m!"Produced-original-path admissions:roots={roots.size};standardOnly={pure.size};unique={unique};admissions={admissions};cached={cached}"
  logInfo "Current seed/step synchrony PRODUCES both opening stack facts;actual first-close path PRODUCES back-character. Live original map source stays before key;current events include key delta exactly once."
  logInfo "Four actual root/nested compact/landed executions USE the new producer twice,SAME original slot through real value/dedent return and second mapping;both nonempty anchor events survive both ancestor returns. All3 exact scoped R2 packets supplied."
  logInfo "Public after-semantic/observed-back ban,old-fixture exclusion,exact legacy axiom set,broad constructor ban/P171 and all Boolean gates PASS. Full independent joined-source replay is still owed;local legacy32-root replay137 retained without waiver."
  logInfo "All3 GLOBAL R2/universal B/BF/remaining ScanTraceGap OPEN;universal retirements0;EOF separate;no closure PR."
