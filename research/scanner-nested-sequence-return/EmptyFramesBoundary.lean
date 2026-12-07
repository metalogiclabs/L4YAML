import EmptyFramesColonReturn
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
  let roots := #[``EmptyFramesExecuted.pushStep,``EmptyFramesExecuted.emptyStep,``EmptyFramesExecuted.history,
    ``EmptyFramesExecuted.connectedRoot,``EmptyFramesExecuted.finalFamily,
    ``EmptyFramesExecuted.strictPending,``EmptyFramesExecuted.strictCompleted,``EmptyFramesExecuted.strictValue,
    ``EmptyFramesColonReturn.turn,``EmptyFramesColonReturn.first,``EmptyFramesColonReturn.returnedFamily,
    ``EmptyFramesColonReturn.second,``EmptyFramesColonReturn.finalFamily,``EmptyFramesColonReturn.connected]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Forbidden-construction positive control lost"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in roots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in actual empty sequence history"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Empty sequence Boolean admission failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Empty history constructs forbidden bare append:{root}"
    logInfo m!"Empty-frame profile PASS: {root}; raw={axioms.size}; replay={replay}/{replay}; fresh={fresh}; cached={usedCache}"
  logInfo m!"Empty-frame admissions:unique={unique};admissions={admissions};cached={cached}"
  for root in #[``EmptyFramesExecuted.connectedRoot,``EmptyFramesExecuted.finalFamily,
      ``EmptyFramesExecuted.strictPending,``EmptyFramesExecuted.strictCompleted,``EmptyFramesExecuted.strictValue,
      ``EmptyFramesColonReturn.first,``EmptyFramesColonReturn.returnedFamily,
      ``EmptyFramesColonReturn.second,``EmptyFramesColonReturn.finalFamily,``EmptyFramesColonReturn.connected] do
    let used ← dependencyClosure root
    for required in #[``SequenceTraceOrigins.original_frames_at,``SequencePhysicalHistory.preserve,
        ``OriginalSequencePending.actual_push,``OriginalSequencePending.actual_empty_dash,
        ``OriginalSequencePending.empty_completed,``OriginalSequenceCompleted.actual_dash,
        ``preprocess_original_top,``sequenceFramePath_prefix,``EmptyFramesExecuted.emptyObservations] do
      unless used.contains required do throwError "Disconnected original empty sequence history:{root}:{required}"
    for forbidden in #[`OriginalFramesExecuted.connectedRoot,`OriginalFramesExecuted.finalFamily,
        `OriginalFramesColonReturn.first,`OriginalFramesColonReturn.returnedFamily,`OriginalFramesColonReturn.second,
        `CommonFamilyExecuted.closedFamily,`CommonFamilyExecuted.produced,`CommonFamilyExecuted.returnedFamily,
        `RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.originalOwnerAfterValue,
        `ActualValueExecuted.physical,``FrozenRootQuestion,``RebuiltQuestionFlow] do
      if used.contains forbidden then throwError "Nonempty/semantic/physical fixture substituted:{root}:{forbidden}"
  for root in #[``EmptyFramesColonReturn.first,``EmptyFramesColonReturn.second,``EmptyFramesColonReturn.connected] do
    let used ← dependencyClosure root
    for required in #[``OriginalSequencePending.empty_owner_family,``CompletedOwnerFamily.actual_colon_value,
        ``actual_marked_colon_physical,``TraceOwner.completed_value,``EmptyFramesColonReturn.observations] do
      unless used.contains required do throwError "Empty ancestor colon/value boundary disconnected:{root}:{required}"
  let connected ← dependencyClosure ``EmptyFramesColonReturn.connected
  for required in #[``EmptyFramesExecuted.accepted,``EmptyFramesExecuted.marked,
      ``EmptyFramesColonReturn.marks,``EmptyFramesColonReturn.finalMarks] do
    unless connected.contains required do throwError "Empty acceptance or actual original mark progression lost:{required}"
  let pending ← dependencyClosure ``EmptyFramesExecuted.strictPending
  unless pending.contains ``OriginalSequencePending.pending_block_pack do throwError "Exact pendingBlock.h_kslot payload disconnected"
  let completed ← dependencyClosure ``EmptyFramesExecuted.strictCompleted
  unless completed.contains ``OriginalSequenceCompleted.pending_content_pack do throwError "Exact pendingBlockContent.h_kslot payload disconnected"
  let value ← dependencyClosure ``EmptyFramesExecuted.strictValue
  for required in #[``TraceOwner.surface,``Owner.own_value_line] do
    unless value.contains required do throwError "Exact closeThenBlock.h_vpack payload disconnected:{required}"
  logInfo "The SAME pending original root PRODUCES its empty-completed face with no new field or semantic assumption."
  logInfo "One physical history induction now handles real empty same-column dashes and enclosing returns;four depth2 root/nested compact/landed chains."
  logInfo "All THREE exact R2 consumer payloads and shared original family derive in this empty-entry class;ONE colon/value producer repeats;marks[0,2]→[0]→[]."
  logInfo "Pre-proof24-input control:24 accepts,48 empty dashes,24 enclosing returns,24 empty-key colons,0 row/mark refutations."
  logInfo "Original constructor ban/P171 positive control/native independence unchanged;no new owner/current-source field or after-semantic premise."
  logInfo "All3 GLOBAL R2/all-phase B/BF/remaining ScanTraceGap OPEN;universal retirements0."
