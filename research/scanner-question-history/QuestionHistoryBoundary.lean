import QuestionHistoryValuePackFixture
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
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
  let inherited ← collectAxioms ``mapQuestionFrame_of_step
  let factory ← collectAxioms ``matched_existing_question
  unless factory.all (fun a => standard.contains a || inherited.contains a) do
    throwError "Existing-row question introduced an additional axiom: {factory}"
  logInfo m!"Existing-row question inherited boundary PASS: raw={factory.size}"
  let negativeControl ← constructionClosure ``P171.traceOf_folded
  let forbiddenArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless negativeControl.contains forbiddenArm do throwError "Bare-document append control failed"
  for target in #[`QuestionHistorySeedFixture.rootProduced,
      `QuestionHistoryNestedFixture.originalAncestorPaysEOF,
      `QuestionHistoryValuePackFixture.currentValuePack] do
    let used ← dependencyClosure target
    for required in #[``MapSource.after_history,``trace_context_after_history,
        ``L4YAML.Proofs.StreamAccum.dispatchContent_plainScalar_key_prod,
        ``L4YAML.Proofs.StreamAccum.dispatchBlockValue_full_prod,
        ``comments_of_preprocess_to_zero,``matched_existing_question,
        `QuestionHistorySeedFixture.firstEntryS,`QuestionHistorySeedFixture.firstEntryT] do
      unless used.contains required do throwError "Disconnected actual completed history: {target}: {required}"
    let built ← constructionClosure target
    for forbidden in #[forbiddenArm,`ImplicitHistoryFixture.advancedSourceS,
        `RebuiltNestedFixture.closedOwner,`PrefixedNestedFixture.closedOwner,
        `FlowKeyFromCloseFixture.ownerPays] do
      if built.contains forbidden then throwError "Disallowed semantic shortcut: {target}: {forbidden}"
    let axioms ← collectAxioms target
    if axioms.contains ``sorryAx then throwError "sorryAx in {target}"
    let mut replays : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Actual history Boolean replay failed: {target}: {claim}"
        replays := replays+1
    logInfo m!"Connected actual completed-history question boundary PASS: {target}; dependencies={used.toList.length}; raw={axioms.size}; replay={replays}/{replays}"
  for target in #[`QuestionHistoryNestedFixture.originalAncestorPaysEOF,
      `QuestionHistoryValuePackFixture.currentValuePack] do
    let used ← dependencyClosure target
    for required in #[``prefixed_matched_question_push,``PrefixedQuestionFlow.of_aligned,
        ``PrefixedQuestionFlow.step,``PrefixedQuestionFlow.close] do
      unless used.contains required do throwError "Disconnected nested history/flow producer: {target}: {required}"
  let payload ← dependencyClosure `QuestionHistoryValuePackFixture.currentValuePack
  unless payload.contains ``PrefixedQuestionFlow.close_valuePack && payload.contains ``Owner.valueLines do
    throwError "Exact closeThenBlock strict payload disconnected"
  let payment ← dependencyClosure `QuestionHistoryNestedFixture.originalAncestorPaysEOF
  for required in #[``Owner.preprocessOriginal,``Owner.scanValueOriginal,``Owner.contentOriginal,
      `QuestionHistoryNestedFixture.nonemptyAncestor] do
    unless payment.contains required do throwError "Missing original ancestor payment: {required}"
  let actualRun ← collectAxioms `QuestionHistorySeedFixture.pairedHistoryProduced
  let mut acceptedReplays : Nat := 0
  for claim in actualRun do
    unless standard.contains claim do
      unless ← L4YAML.replayBooleanAxiom claim do throwError "Accepted-future Boolean replay failed: {claim}"
      acceptedReplays := acceptedReplays+1
  logInfo m!"Actual paired history and accepted future PASS: raw={actualRun.size}; replay={acceptedReplays}/{acceptedReplays}"
  logInfo "No after source, bare-document append or native semantic oracle; actual nonempty history feeds existing-row question, nested flow and strict ancestor payload. All universal roots remain OPEN."
