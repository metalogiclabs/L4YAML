import ActualColonExecuted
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
  let pure := #[``actual_landed_colon_layout,``TraceOwner.restrictOriginal,``ValueTraceOrigins.depth0]
  let actual := #[``CompletedTraceOrigins.actual_landed_colon,``ActualColonExecuted.produced,
    ``ActualColonExecuted.actualRow,``ActualColonExecuted.retainedValueParent,``ActualColonExecuted.connected]
  let env ← getEnv
  if let some info := env.find? ``CompletedTraceOrigins.actual_landed_colon then
    let mut ty := info.type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``ParentTraceRetain,``ParentSlotPair,``MapSourcePair,
          ``L4YAML.Surface.SIndent,``L4YAML.Surface.SSLComments,``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TDepth0,``TLYamlStream,``True] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Caller owner/layout/after route escape: {forbidden}"
      ty := body
  let mut replayCache : NameMap Bool := {}
  for root in pure ++ actual do
    liftM (IO.println s!"Starting actual-colon audit: {root}")
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in actual colon return"
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Colon standard profile exceeded: {root}: {axioms}"
    let mut replays : Nat := 0
    let mut fresh : Nat := 0
    let mut cached : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := replayCache.find? claim then
            Pure.pure result
          else L4YAML.replayBooleanAxiom claim
        if replayCache.contains claim then cached := cached+1 else fresh := fresh+1
        replayCache := replayCache.insert claim admitted
        unless admitted do throwError "Colon Boolean replay failed: {root}: {claim}"
        replays := replays+1
    let built ← constructionClosure root
    let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Bare-append positive control failed"
    if built.contains bad then throwError "Actual colon constructs bare append: {root}"
    logInfo m!"Actual-colon return profile PASS: {root}; raw={axioms.size}; replay={replays}/{replays}; fresh={fresh}; cached={cached}"
  for root in #[``CompletedTraceOrigins.actual_landed_colon,``ActualColonExecuted.produced,
      ``ActualColonExecuted.retainedValueParent,``ActualColonExecuted.connected] do
    let used ← dependencyClosure root
    for required in #[``CompletedTraceOrigins.original_owners,``actual_landed_colon_layout,
        ``TraceOwner.restrictOriginal,``Owner.restrictOriginal,
        ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TPendingNode.colon_step,
        ``L4YAML.Proofs.StreamAccum.indicator_floor_colon_at_col_of_save,
        ``L4YAML.Proofs.RegisterWitness.scanValue_markedCols] do
      unless used.contains required do throwError "Disconnected actual original colon production: {root}: {required}"
    for forbidden in #[`RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.originalOwnerAfterValue,
        `SequenceR2Fixture.rootProduced,`SequenceR2Fixture.sourceAfterValue,`TracePrefixFixture.separated] do
      if used.contains forbidden then throwError "Old semantic return fixture: {root}: {forbidden}"
  for root in #[``ActualColonExecuted.retainedValueParent,``ActualColonExecuted.connected] do
    let used ← dependencyClosure root
    for required in #[``TraceOwner.value_parent,``ActualColonExecuted.actualRow,``ActualColonExecuted.consumed] do
      unless used.contains required do throwError "Disconnected after-colon retained value source: {root}: {required}"
  let connected ← dependencyClosure ``ActualColonExecuted.connected
  for required in #[``ActualColonExecuted.step,``ActualColonExecuted.markedAfter,``TraceOriginsExecuted.marked,
      ``ValueTraceOrigins.depth0] do
    unless connected.contains required do throwError "Disconnected real step/nonempty ancestor/value TDepth0: {required}"
  logInfo "Current completed original-owner family + actual marked later-line colon walk/dispatch and physical Next/NIC/last-real/later/nonzero guards PRODUCE comments, exact indent, selected original owners, actual T value park/event coupling and TDepth0."
  logInfo "Four root/nested compact/landed executions derive actual after-row and consumed mark, producing retained VALUE parent; nested marks[0,2] -> [0] exercise nonempty ancestor domain."
  logInfo "Actual value-content completion, other colon guards and same-row/dedented/property/flow/sequence/finished phases plus all3 global R2/B/BF/ScanTraceGap remain OPEN; zero universal retirements."
