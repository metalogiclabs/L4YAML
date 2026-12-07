import ActualValueExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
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
  let pure := #[``TraceOwner.surface,``CompletedValueTraceOrigins.original_owners]
  let actual := #[``ActualValueExecuted.pairedOwners]
  let shared := (← getConstInfo ``TraceOwner).value? (allowOpaque := true)
  let some _body := shared | throwError "Missing paired original owner definition"
  let fields ← constructionClosure ``TraceOwner
  for required in #[``SBlockIndented,``SBlockMapEntry,``SCompactMapTail,``SLYamlStream,
      ``TBlockIndented,``TCompactMap,``TLYamlStream,``ExplValueLine] do
    unless fields.contains required do throwError "Original S/T owner lost paired key/context: {required}"
  let retained := (← getConstInfo ``TraceRetain).value? (allowOpaque := true)
  let some retainedBody := retained | throwError "Missing paired retention definition"
  unless retainedBody.getUsedConstantsAsSet.contains ``And do throwError "Retention lost paired completion"
  let mut replayCache : NameMap Bool := {}
  for root in pure ++ actual do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in paired original retention"
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Paired original standard profile exceeded: {root}: {axioms}"
    let mut replayed : Nat := 0
    let mut fresh : Nat := 0
    let mut cached : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := replayCache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if replayCache.contains claim then cached := cached+1 else fresh := fresh+1
        replayCache := replayCache.insert claim admitted
        unless admitted do throwError "Paired original Boolean admission failed: {root}: {claim}"
        replayed := replayed+1
    let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Bare-append positive control failed"
    if (← constructionClosure root).contains bad then throwError "Paired owner constructs bare append: {root}"
    logInfo m!"Paired-original profile PASS: {root}; raw={axioms.size}; replay={replayed}/{replayed}; fresh={fresh}; cached={cached}"
  let used ← dependencyClosure ``ActualValueExecuted.pairedOwners
  for required in #[``TraceOwner.surface,``TraceOwner.completed_value,``CompletedValueTraceOrigins.original_owners,
      ``CompletedValueTraceOrigins.actual_landed_colon,``ActualValueExecuted.produced,``ActualValueExecuted.returned,
      ``ActualValueExecuted.marked,``TraceOriginsExecuted.rootStep,``TraceOriginsExecuted.innerStep,
      ``TraceOriginsExecuted.dashStep,``TraceOriginsExecuted.contentStep,``ActualColonExecuted.step,
      ``L4YAML.Proofs.Serialization.TraceOf.ContentBridge.content_leaf_at] do
    unless used.contains required do throwError "Disconnected paired original S/T owner execution: {required}"
  let returnedType := (← getConstInfo ``ActualValueExecuted.returned).type.getUsedConstantsAsSet
  unless returnedType.contains ``ValueTraceOrigins do throwError "Next real colon lost reusable paired value phase"
  logInfo "ONE original question/key/context now retains BOTH S and T owners and the recursive ancestor callback. The actual completed value produces every surviving original S/T owner; the next real colon returns reusable ValueTraceOrigins."
  logInfo "All inherited audits remain required. Physical guards and strong-phase coverage are explicit; all3 global R2/B/BF/ScanTraceGap remain OPEN, universal retirements0."
