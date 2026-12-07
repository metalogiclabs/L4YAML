import ColonValueExecuted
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
  let pure := #[``marked_column_le_current,``marked_register_at_top,``scanValue_top_at_cursor,
    ``scanValue_selected_survives_false,``scanValue_selected_consumed,``actual_marked_colon_top]
  let produced := #[``actual_marked_colon_physical,
    ``CompletedTraceOrigins.actual_colon_value,``CompletedValueTraceOrigins.actual_colon_value]
  let actual := #[``ColonValueExecuted.produced,``ColonValueExecuted.connected,``ColonValueExecuted.repeated,``ColonValueExecuted.repeatedConnected]
  let env ← getEnv
  for root in #[``CompletedTraceOrigins.actual_colon_value,``CompletedValueTraceOrigins.actual_colon_value] do
    if let some info := env.find? root then
      let mut ty := info.type
      while let .forallE _ binder body _ := ty do
        for forbidden in #[``Owner,``TraceOwner,``ValueTraceOrigins,``ParentTraceRetain,``ParentSlotPair,``MapSourcePair,
            ``SIndent,``SSLComments,``TBlockIndented,``SBlockIndented,``TDepth0,``TLYamlStream,``True,
            ``L4YAML.Scanner.ScannerState.currentIndent,``Nat.sub] do
          if binder.getUsedConstantsAsSet.contains forbidden then throwError "Caller after-source/layout/row/consumed-mark escape: {root}: {forbidden}"
        ty := body
  let mut replayCache : NameMap Bool := {}
  for root in pure ++ produced ++ actual do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in colon physical production"
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Colon physical standard profile exceeded: {root}: {axioms}"
    let mut replayed : Nat := 0
    let mut fresh : Nat := 0
    let mut cached : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := replayCache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if replayCache.contains claim then cached := cached+1 else fresh := fresh+1
        replayCache := replayCache.insert claim admitted
        unless admitted do throwError "Colon physical Boolean admission failed: {root}: {claim}"
        replayed := replayed+1
    let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Bare-append positive control failed"
    if (← constructionClosure root).contains bad then throwError "Colon physical producer constructs bare append: {root}"
    logInfo m!"Colon-physical profile PASS: {root}; raw={axioms.size}; replay={replayed}/{replayed}; fresh={fresh}; cached={cached}"
  for root in #[``CompletedTraceOrigins.actual_colon_value,``CompletedValueTraceOrigins.actual_colon_value,
      ``ColonValueExecuted.produced,``ColonValueExecuted.connected,``ColonValueExecuted.repeated,``ColonValueExecuted.repeatedConnected] do
    let used ← dependencyClosure root
    for required in #[``actual_marked_colon_top,``actual_marked_colon_physical,``marked_register_at_top,
        ``scanValue_selected_survives_false,``scanValue_selected_consumed,``scanValue_top_at_cursor,
        ``ValueTraceOrigins.actual_leaf,``TraceOwner.completed_value,``Owner.completed_value_lines,
        ``L4YAML.Proofs.PendingKeySound.closeAt_marked,``L4YAML.Proofs.Serialization.TraceOf.ContentBridge.content_leaf_at] do
      unless used.contains required do throwError "Disconnected generic colon metadata/value production: {root}: {required}"
    for forbidden in #[`ActualValueExecuted.physical,`RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.originalOwnerAfterValue,
        `SequenceR2Fixture.rootProduced,`SequenceR2Fixture.sourceAfterValue,`TracePrefixFixture.separated] do
      if used.contains forbidden then throwError "Finite after-row/consumed-mark or semantic fixture used: {root}: {forbidden}"
  let used ← dependencyClosure ``ColonValueExecuted.repeatedConnected
  for required in #[``ColonValueExecuted.produced,``ColonValueExecuted.repeated,``ColonValueExecuted.finalStep,
      ``ColonValueExecuted.finalMarked,``ActualValueExecuted.marked,``ActualValueExecuted.outerStep] do
    unless used.contains required do throwError "Disconnected reusable two-value/ancestor execution: {required}"
  logInfo "Actual marked later-line colon PRODUCES post-row and own-mark consumption; both sequence-completed and value-completed phases compose it with the proper actual reader without caller row/consumed-mark/after-source."
  logInfo "Four actual colon/value executions produce all original S/T owners; two nested chains repeat the same producer through the outer colon AND final value, with nonempty intermediate mark[0]."
  logInfo "Remaining physical/question/sequence/property/flow/finished/opening/EOF phases and all3 global R2/B/BF/ScanTraceGap remain OPEN; zero universal retirements."
