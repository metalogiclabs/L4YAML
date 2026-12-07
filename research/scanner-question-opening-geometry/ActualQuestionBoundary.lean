import ActualQuestionExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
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
  for root in #[``actual_question_layout,``MapOpening.of_actual_question_layout,``ParentSlotPair.reindex] do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Layout exceeded standard foundations: {root}: {axioms}"
    logInfo m!"Actual question layout standard profile PASS: {root}; raw={axioms.size}"
  let generic := ``QuestionSourcePairs.actual_question_push
  let env ← getEnv
  if let some info := env.find? generic then
    for forbidden in #[``ParentSlotPair,``MapOpening,``MapSource,``True] do
      if info.type.getUsedConstantsAsSet.contains forbidden then
        throwError "Caller-supplied parent/opening/source escape: {forbidden}"
  for root in #[generic,``ActualQuestionExecuted.phase,``ActualQuestionExecuted.closedPairs] do
    let used ← dependencyClosure root
    for required in #[``actual_question_layout,``MapOpening.of_actual_question_layout,
        ``QuestionSourcePairs.parent,``paired_question_push,``MapSourcePair.of_parent,
        ``ParentSlotPair.preprocess,``L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_landing,
        ``L4YAML.Proofs.PreprocessIndentStable.scanKey_tab_ne,
        ``L4YAML.Proofs.TabIndentBridge.tabRun_scan_of_located] do
      unless used.contains required do throwError "Disconnected actual question phase producer: {root}: {required}"
    for forbidden in #[`RebuiltNestedFixture.typedOpening,`RebuiltNestedFixture.rootProduced,
        `RebuiltNestedFixture.nestedProduced,`RebuiltNestedFixture.depthNested,
        `RebuiltNestedFixture.closedOwner,`RebuiltNestedFixture.openingFacts,
        ``PairedSourceExecuted.nestedPhase,``PairedSourceExecuted.pairsAtClose,
        `ImplicitKeyOpeningFixture.futureSequence,`AlignedFlowOpeningFixture.actualContent] do
      if used.contains forbidden then throwError "Old opening/phase oracle: {root}: {forbidden}"
    let built ← constructionClosure root
    let badArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    let control ← constructionClosure ``P171.traceOf_folded
    unless control.contains badArm do throwError "Bare-append positive control failed"
    if built.contains badArm then throwError "Question geometry uses bare-document append"
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in actual question geometry"
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Question-geometry Boolean replay failed: {claim}"
        replays := replays+1
    if root == generic then unless replays = 2 do throwError "Generic question inherited boundary changed"
    logInfo m!"Question phase with produced parent/opening PASS: {root}; raw={axioms.size}; replay={replays}/{replays}"
  logInfo "Current paired question phase plus real deeper question walk/dispatch and ScanBundle PRODUCES parent, whitespace MapOpening, original child pair and live T park; no parent/opening/after-source premise."
  logInfo "Same-row question, other reachable phases and finished openings remain OPEN; global B/BF, all three R2 roots and ScanTraceGap remain OPEN."
