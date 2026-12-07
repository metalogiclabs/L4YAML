import CommonFamilyExecuted
import ActualColonValue
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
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
  let pureRoots := #[``CompletedTraceOrigins.owner_family,``CompletedValueTraceOrigins.owner_family]
  let producedRoots := #[``OriginalQuestionFlow.owner_family,``CompletedOwnerFamily.actual_landed_colon,
    ``CompletedOwnerFamily.actual_colon_value]
  let actualRoots := #[``CommonFamilyExecuted.closedFamily,``CommonFamilyExecuted.produced,
    ``CommonFamilyExecuted.returnedFamily,``CommonFamilyExecuted.connected,``CommonFamilyExecuted.repeated,
    ``CommonFamilyExecuted.repeatedConnected,``CommonFamilyExecuted.erasedPrefixRefuted]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do
    throwError "Original forbidden-construction positive control lost"
  let shape := (← getConstInfo ``CompletedOwnerFamily.mk).type.getUsedConstantsAsSet
  for required in #[``TraceOwner,``L4YAML.Proofs.RegisterWitness.markedCols,
      ``L4YAML.Proofs.Serialization.TraceOf.DocBridge.TSLYamlStream,``Eq] do
    unless shape.contains required do throwError "Common owner family lost original/current coupling: {required}"
  if shape.contains ``Owner then throwError "Duplicate independent S owner introduced in common family"
  let mut cache : NameMap Bool := {}
  let mut unique : Nat := 0
  let mut admissions : Nat := 0
  let mut cached : Nat := 0
  for root in pureRoots ++ producedRoots ++ actualRoots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in common family"
    if pureRoots.contains root then
      unless axioms.all standard.contains do throwError "Common-family standard profile exceeded: {root}: {axioms}"
    let mut replay : Nat := 0
    let mut fresh : Nat := 0
    let mut usedCache : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := cache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if cache.contains claim then usedCache := usedCache+1 else fresh := fresh+1
        cache := cache.insert claim admitted
        unless admitted do throwError "Common-family Boolean admission failed: {root}: {claim}"
        replay := replay+1
    unique := unique+fresh
    admissions := admissions+replay
    cached := cached+usedCache
    if (← constructionClosure root).contains bad then throwError "Common family constructs forbidden bare append: {root}"
    logInfo m!"Common-family profile PASS: {root}; raw={axioms.size}; replay={replay}/{replay}; fresh={fresh}; cached={usedCache}"
  logInfo m!"Common-family admissions:unique={unique};admissions={admissions};cached={cached}"
  for root in #[``CompletedOwnerFamily.actual_landed_colon,``CompletedOwnerFamily.actual_colon_value] do
    let info ← getConstInfo root
    let mut ty := info.type
    while let .forallE _ binder body _ := ty do
      for forbidden in #[``Owner,``TraceOwner,``ValueTraceOrigins,``ParentTraceRetain,``ParentSlotPair,
          ``SIndent,``SSLComments,``TBlockIndented,``SBlockIndented,``TDepth0,``TLYamlStream,``True,
          ``L4YAML.Scanner.ScannerState.currentIndent,``Nat.sub] do
        if binder.getUsedConstantsAsSet.contains forbidden then throwError "Common colon caller after-source/layout/row escape: {root}: {forbidden}"
      ty := body
  for root in #[``CommonFamilyExecuted.produced,``CommonFamilyExecuted.returnedFamily,
      ``CommonFamilyExecuted.connected,``CommonFamilyExecuted.repeated,``CommonFamilyExecuted.repeatedConnected] do
    let used ← dependencyClosure root
    for required in #[``CompletedOwnerFamily.actual_colon_value,``OriginalQuestionFlow.owner_family,
        ``CommonFamilyExecuted.actualPath,``CommonFamilyExecuted.closedEvents,``TraceOwner,
        ``actual_marked_colon_physical,``ValueTraceOrigins.actual_leaf,``TraceOwner.completed_value] do
      unless used.contains required do throwError "Disconnected common producer chain: {root}: {required}"
    for forbidden in #[``CompletedTraceOrigins.actual_colon_value,``CompletedValueTraceOrigins.actual_colon_value,
        ``FrozenRootQuestion,``RebuiltQuestionFlow,`RebuiltNestedFixture.closedOwner,
        `RebuiltNestedFixture.originalOwnerAfterValue,`TracePrefixFixture.separated] do
      if used.contains forbidden then throwError "Phase-specific or semantic fixture substituted: {root}: {forbidden}"
  let repeated ← dependencyClosure ``CommonFamilyExecuted.repeatedConnected
  for required in #[``CompletedValueTraceOrigins.owner_family,``CommonFamilyExecuted.returnedFamily,
      ``CommonFamilyExecuted.repeated,``CommonFamilyExecuted.marked,``CommonFamilyExecuted.finalMarked] do
    unless repeated.contains required do throwError "Common interface not actually reused: {required}"
  logInfo "Sequence,value and flow completed keys produce ONE current original S/T family; surface projection is not duplicated."
  logInfo "ONE actual colon/value producer handles actual flow return and repeats through the next outer colon/final value. Nonempty anchor/alias assurance prefix is preserved; erasure is refuted."
  logInfo "All3 global R2 roots,universal all-phase ownership/B/BF andremaining ScanTraceGap OPEN;universal retirements0."
