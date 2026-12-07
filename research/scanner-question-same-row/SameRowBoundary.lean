import SameRowHistory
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
      ``QuestionSourcePairs.actual_same_question_source] do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Same-row history exceeded standard foundations: {root}: {axioms}"
    let used ← dependencyClosure root
    for required in #[``actual_question_layout,``TBlockMapEntry.explicitEmpty,``TBlockIndented.empty] do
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
  logInfo "Same-column question produces both completed empty-entry histories and advances current original S/T context at retained BEFORE row."
  logInfo "After-row production/live next-phase assembly, dedented questions, other phases, global B/BF and all3 R2 roots remain OPEN."
