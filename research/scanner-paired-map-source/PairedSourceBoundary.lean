import PairedSourceExecuted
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
  let generic := #[``MapSourcePair.reindex,``MapSourcePair.after_history,``MapSourcePair.preprocess,
    ``MapSourcePair.scanValue,``MapSourcePair.question_parent,``MappingSourcePairs.surface,
    ``MapSourcePair.scanKey,``MappingSourcePairs.scanKey_old,``MappingSourcePairs.scanKey_noPush,
    ``MappingSourcePairs.seed,``MappingSourcePairs.restrict,``MappingSourcePairs.preprocess,
    ``MappingSourcePairs.flow_dispatch,``MappingSourcePairs.flow_step,``MappingSourcePairs.flow_path,
    ``seed_question_indents,``seed_question_produces_pairs,``trace_fill_one,
    ``MapOpening.trace_embed,``MapSourcePair.question_parent_pair,``MapSourcePair.of_parent,
    ``ParentSlotPair.scanKey,``ParentSlotPair.preprocess,``QuestionSourcePairs.parent,
    ``paired_question_push,``seed_question_phase]
  let inherited := #[``seed_question_produces_pairs,``paired_question_push,``seed_question_phase]
  let env ← getEnv
  for root in generic ++ #[``PairedSourceExecuted.rootPhase,``PairedSourceExecuted.nestedPhase,
      ``PairedSourceExecuted.pairsAtClose] do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in paired producer: {root}"
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Paired-source Boolean replay failed: {root}: {claim}"
        replays := replays+1
    if generic.contains root then
      if inherited.contains root then
        unless replays = 2 do throwError "Changed inherited generic replay boundary: {root}: {replays}"
      else
        unless axioms.all standard.contains do throwError "Generic exceeded standard foundations: {root}"
      if let some info := env.find? root then
        if info.type.getUsedConstantsAsSet.contains ``True then throwError "True escape in paired generic statement: {root}"
    let used ← dependencyClosure root
    for forbidden in #[`RebuiltNestedFixture.rootProduced,`RebuiltNestedFixture.nestedProduced,
        `RebuiltNestedFixture.depthNested,`RebuiltNestedFixture.openingFacts,
        `RebuiltNestedFixture.openingCorr,`RebuiltNestedFixture.alignedOpen,
        `RebuiltNestedFixture.frozenOpen,`RebuiltNestedFixture.phaseOpen,`RebuiltNestedFixture.closedOwner,
        `PrefixedNestedFixture.closedOwner,`ImplicitKeyOpeningFixture.futureSequence,
        `ImplicitKeyOpeningFixture.route,`FrozenRootQuestionFixture.keyBody,
        `AlignedFlowOpeningFixture.actualContent] do
      if used.contains forbidden then throwError "Old semantic fixture shortcut: {root}: {forbidden}"
    let built ← constructionClosure root
    let badArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    let control ← constructionClosure ``P171.traceOf_folded
    unless control.contains badArm do throwError "Bare-append positive control failed"
    if built.contains badArm then throwError "Paired source uses bare-document append: {root}"
    logInfo m!"Paired-source production/transport profile PASS: {root}; raw={axioms.size}; replay={replays}/{replays}"
  let nested ← dependencyClosure ``PairedSourceExecuted.nestedPhase
  for required in #[``seed_question_phase,``seed_question_produces_pairs,``QuestionSourcePairs.parent,
      ``paired_question_push,``MapSourcePair.of_parent,``MapOpening.trace_embed,
      ``ParentSlotPair.preprocess,``MappingSourcePairs.preprocess,``MappingSourcePairs.scanKey_old,
      ``question_step_from_history] do
    unless nested.contains required do throwError "Actual paired nested producer disconnected: {required}"
  let closed ← dependencyClosure ``PairedSourceExecuted.pairsAtClose
  for required in #[``PairedSourceExecuted.nestedPhase,``MappingSourcePairs.flow_dispatch,
      ``MappingSourcePairs.flow_path,``MappingSourcePairs.flow_step] do
    unless closed.contains required do throwError "Actual all-row flow preservation disconnected: {required}"
  logInfo "Actual seed question produces every paired map row; actual nested question constructs both child contexts from same original parent; actual first close retains both original maps and marks [0,2]."
  logInfo "Paired type/transport overlaps independently qualified sibling abfe9858; that representation is reused conceptually, not a new discovery. New boundary is question source/parent production and all-row phase transport."
  logInfo "Universal active-parent/opening production at every phase, all three R2 roots, B/BF and ScanTraceGap remain OPEN; zero universal retirements."
