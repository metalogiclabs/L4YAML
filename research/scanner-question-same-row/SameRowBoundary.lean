import SameRowExecuted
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
  for root in #[``actual_same_question_history,``MapSourcePair.actual_same_question,
      ``QuestionSourcePairs.actual_same_question_source,``preprocess_indents_at_or_right] do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Same-row history exceeded standard foundations: {root}: {axioms}"
    let used ← dependencyClosure root
    for required in (if root == ``preprocess_indents_at_or_right then #[] else
        #[``actual_question_layout,``TBlockMapEntry.explicitEmpty,``TBlockIndented.empty]) do
      unless used.contains required do throwError "Actual empty-entry completion disconnected: {root}: {required}"
    if used.contains ``MapOpening.of_actual_question_layout then throwError "Same-row route wrongly calls deeper-opening producer"
    let built ← constructionClosure root
    let badArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    let control ← constructionClosure ``P171.traceOf_folded
    unless control.contains badArm do throwError "Bare-append positive control failed"
    if built.contains badArm then throwError "Same-row history uses bare-document append"
    logInfo m!"Actual same-row history standard profile PASS: {root}; raw={axioms.size}"
  let used ← dependencyClosure ``QuestionSourcePairs.actual_same_question_source
  for required in #[``QuestionSourcePairs.parent,``MapSourcePair.after_history,``MapSource.after_history,
      ``trace_context_after_history] do
    unless used.contains required do throwError "Current-phase original paired context disconnected: {required}"
  let env ← getEnv
  if let some info := env.find? ``QuestionSourcePairs.actual_same_question_phase then
    for forbidden in #[``MapSourcePair,``MapSource,``ParentSlotPair,``MapOpening,``TMapPrefix,``True] do
      if info.type.getUsedConstantsAsSet.contains forbidden then
        throwError "Same-row phase has caller source/history/opening escape: {forbidden}"
  for root in #[``QuestionSourcePairs.actual_same_question_phase,``SameRowExecuted.phase,``SameRowExecuted.current] do
    let used ← dependencyClosure root
    for required in #[``QuestionSourcePairs.actual_same_question_source,``preprocess_indents_at_or_right,
        ``MapSourcePair.after_history,``MapSourcePair.scanKey,``MappingSourcePairs.scanKey_noPush,
        ``question_step_from_history,``mapQuestionFrame_of_step] do
      unless used.contains required do throwError "Disconnected actual same-row phase: {root}: {required}"
    for forbidden in #[``QuestionSourcePairs.actual_question_push,``paired_question_push,
        ``MapOpening.of_actual_question_layout,`RebuiltNestedFixture.rootProduced,
        `RebuiltNestedFixture.nestedProduced,`RebuiltNestedFixture.typedOpening] do
      if used.contains forbidden then throwError "Same-row phase uses deeper/old source oracle: {forbidden}"
    let built ← constructionClosure root
    if built.contains `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue then
      throwError "Same-row phase uses bare-document append"
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorry in same-row phase"
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Same-row phase Boolean replay failed: {claim}"
        replays := replays+1
    if root == ``QuestionSourcePairs.actual_same_question_phase then
      unless replays = 2 do throwError "Changed generic same-row inherited boundary"
    logInfo m!"Actual same-row phase profile PASS: {root}; raw={axioms.size}; replay={replays}/{replays}"
  logInfo "Same-column question PRODUCES completed histories, original paired after-row source, all old row contexts and live T park from current phase and real execution; no after row/context/history premise."
  logInfo "Dedented questions, scalar/property/sequence and finished phases, global B/BF and all3 R2 roots remain OPEN; zero universal retirements."
