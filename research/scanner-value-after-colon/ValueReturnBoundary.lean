import ActualValueExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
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
  let pure := #[``TraceOwner.completed_value,``Owner.completed_value_lines,``CompletedValueTraceOrigins.depth0]
  let actual := #[``ValueTraceOrigins.actual_leaf,``CompletedValueTraceOrigins.actual_landed_colon,
    ``ActualValueExecuted.produced,``ActualValueExecuted.connected,``ActualValueExecuted.returned,``ActualValueExecuted.nestedConnected]
  let env ← getEnv
  for root in #[``ValueTraceOrigins.actual_leaf,``CompletedValueTraceOrigins.actual_landed_colon] do
    if let some info := env.find? root then
      let mut ty := info.type
      while let .forallE _ binder body _ := ty do
        for forbidden in #[``Owner,``TraceOwner,``ParentTraceRetain,``ParentSlotPair,``MapSourcePair,
            ``L4YAML.Surface.SIndent,``L4YAML.Surface.SSLComments,``TBlockIndented,``SBlockIndented,
            ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TDepth0,``TLYamlStream,``True] do
          if binder.getUsedConstantsAsSet.contains forbidden then throwError "Caller owner/completed value/layout/after route escape: {root}: {forbidden}"
        ty := body
  let liveType := (← getConstInfo ``CompletedValueTraceOrigins.live).type.getUsedConstantsAsSet
  for required in #[``DocBridge.TSLYamlStream,``TPendingNode,``HAppend.hAppend,``List.instAppend,``Eq] do
    unless liveType.contains required do throwError "Completed value lost actual event coupling: {required}"
  let mut replayCache : NameMap Bool := {}
  for root in pure ++ actual do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in actual value/ancestor return"
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Value standard profile exceeded: {root}: {axioms}"
    let mut replays : Nat := 0
    let mut fresh : Nat := 0
    let mut cached : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := replayCache.find? claim then Pure.pure result
          else L4YAML.replayBooleanAxiom claim
        if replayCache.contains claim then cached := cached+1 else fresh := fresh+1
        replayCache := replayCache.insert claim admitted
        unless admitted do throwError "Value Boolean replay failed: {root}: {claim}"
        replays := replays+1
    let built ← constructionClosure root
    let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Bare-append positive control failed"
    if built.contains bad then throwError "Actual value/ancestor constructs bare append: {root}"
    logInfo m!"Actual-value return profile PASS: {root}; raw={axioms.size}; replay={replays}/{replays}; fresh={fresh}; cached={cached}"
  for root in #[``ValueTraceOrigins.actual_leaf,``ActualValueExecuted.produced,``ActualValueExecuted.connected,
      ``ActualValueExecuted.returned,``ActualValueExecuted.nestedConnected] do
    let used ← dependencyClosure root
    for required in #[``TraceOwner.completed_value,``Owner.completed_value_lines,
        ``L4YAML.Proofs.Serialization.TraceOf.ContentBridge.content_leaf_at,``actual_leaf_silent,
        ``TPendingNode.content_sep_of_preprocess,``L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols,
        ``marked_le_top_row] do
      unless used.contains required do throwError "Disconnected actual completed-value/original-owner production: {root}: {required}"
    for forbidden in #[`RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.originalOwnerAfterValue,
        `SequenceR2Fixture.rootProduced,`SequenceR2Fixture.sourceAfterValue,`TracePrefixFixture.separated] do
      if used.contains forbidden then throwError "Old semantic value/ancestor fixture: {root}: {forbidden}"
  for root in #[``CompletedValueTraceOrigins.actual_landed_colon,``ActualValueExecuted.returned,``ActualValueExecuted.nestedConnected] do
    let used ← dependencyClosure root
    for required in #[``CompletedValueTraceOrigins.live,``actual_landed_colon_layout,``TraceOwner.colon_return,
        ``TraceOwner.restrictOriginal,``TPendingNode.colon_step,``L4YAML.Proofs.RegisterWitness.scanValue_markedCols] do
      unless used.contains required do throwError "Disconnected original next-colon consumer: {root}: {required}"
  let valueUsed ← dependencyClosure ``ActualValueExecuted.connected
  for required in #[``ActualValueExecuted.step,``ActualValueExecuted.marked,``CompletedValueTraceOrigins.depth0] do
    unless valueUsed.contains required do throwError "Disconnected real value step/current mark/TDepth0: {required}"
  let nestedUsed ← dependencyClosure ``ActualValueExecuted.nestedConnected
  for required in #[``ActualValueExecuted.step,``ActualValueExecuted.outerStep,``ActualValueExecuted.marked,
      ``ActualValueExecuted.outerMarked,``ActualValueExecuted.returned,``ActualColonExecuted.produced] do
    unless nestedUsed.contains required do throwError "Disconnected real nested value-to-ancestor chain: {required}"
  logInfo "CURRENT original value park plus actual proper plain/quoted reader PRODUCES value, every surviving original T owner, S value lines, arbitrary mapping-tail return and actual event-coupled T park."
  logInfo "Physical guards: at/right value landing, currentIndent+1=cursor column, selected own mark consumed. Four real executions derive every guard; two nested executions then PRODUCE the next real original-ancestor colon park, marks[0,2]->[0]->[0]->[]."
  logInfo "Final value/EOF and remaining physical/question/sequence/property/flow/finished/opening phases plus all3 global R2/B/BF/ScanTraceGap remain OPEN; zero universal retirements."
