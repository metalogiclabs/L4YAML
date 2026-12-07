import OriginalFramesColonReturn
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
  let roots := #[``OriginalFramesColonReturn.turn,``OriginalFramesColonReturn.first,
    ``OriginalFramesColonReturn.returnedFamily,``OriginalFramesColonReturn.second,
    ``OriginalFramesColonReturn.finalFamily,``OriginalFramesColonReturn.connected]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Forbidden-construction positive control lost"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in roots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original frame ancestor return"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Frame-colon Boolean admission failed:{root}:{claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Frame ancestor return constructs forbidden bare append:{root}"
    logInfo m!"Frame-colon profile PASS: {root}; raw={axioms.size}; replay={replay}/{replay}; fresh={fresh}; cached={usedCache}"
  logInfo m!"Frame-colon admissions:unique={unique};admissions={admissions};cached={cached}"
  let mut ty := (← getConstInfo ``OriginalFramesColonReturn.turn).type
  while let .forallE _ binder body _ := ty do
    for forbidden in #[``Owner,``TraceOwner,``SeqSlotPair,``SeqTraceRetain,``SIndent,``SSLComments,
        ``TBlockIndented,``SBlockIndented,``TLYamlStream,``True] do
      if binder.getUsedConstantsAsSet.contains forbidden then throwError "Frame colon caller after-semantic escape:{forbidden}"
    ty := body
  for root in #[``OriginalFramesColonReturn.first,``OriginalFramesColonReturn.returnedFamily,
      ``OriginalFramesColonReturn.second,``OriginalFramesColonReturn.finalFamily,``OriginalFramesColonReturn.connected] do
    let used ← dependencyClosure root
    for required in #[``OriginalFramesExecuted.connectedRoot,``SequencePhysicalHistory.preserve,
        ``OriginalSequencePending.actual_push,``OriginalSequencePending.actual_leaf,``OriginalSequenceCompleted.actual_dash,
        ``OriginalSequenceCompleted.owner_family,``CompletedOwnerFamily.actual_colon_value,
        ``CompletedOwnerFamily.actual_landed_colon,``actual_marked_colon_physical,
        ``ValueTraceOrigins.actual_leaf,``TraceOwner.completed_value,``OriginalFramesColonReturn.observations] do
      unless used.contains required do throwError "Disconnected original frame→colon→value→ancestor chain:{root}:{required}"
    for forbidden in #[`CommonFamilyExecuted.closedFamily,`CommonFamilyExecuted.produced,`CommonFamilyExecuted.returnedFamily,
        `CommonFamilyExecuted.repeated,`NestedReturnExecuted.produced,`NestedReturnExecuted.completed,
        `RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.originalOwnerAfterValue,
        `ActualValueExecuted.physical,``FrozenRootQuestion,``RebuiltQuestionFlow] do
      if used.contains forbidden then throwError "Separate semantic/physical fixture substituted:{root}:{forbidden}"
  let connected ← dependencyClosure ``OriginalFramesColonReturn.connected
  for required in #[``OriginalFramesColonReturn.second,``OriginalFramesColonReturn.marks,``OriginalFramesColonReturn.finalMarks] do
    unless connected.contains required do throwError "Repeated ancestor family or nonvacuous mark progression lost:{required}"
  logInfo "The SAME root's finite actual history produces the family used by ONE colon/value producer through two ancestor returns;marks[0,2]→[0]→[]."
  logInfo "Four depth3 root/nested compact/landed first returns and two nested outer/final value returns;no after-row/layout/owner/consumption premise."
  logInfo "Original constructor ban/P171 positive control/native independence unchanged."
  logInfo "All3 GLOBAL R2/all-phase B/BF/remaining ScanTraceGap OPEN;universal retirements0."
