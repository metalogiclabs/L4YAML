import RebuiltNestedFixture
import RebuiltValuePackFixture
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.OwnerSource

private def dependencyClosure (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let mut pending := [root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if !seen.contains name then
      seen := seen.insert name
      if let some info := env.find? name then
        pending := info.getUsedConstantsAsSet.toList ++ pending
  return seen

run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  for name in #[
      ``Owner.restrictOriginal,``Owner.preprocessOriginal,
      ``Owner.scanValueOriginal,``Owner.contentOriginal,
      ``FrozenRootQuestion.actual_floor,
      ``RebuiltQuestionFlow.of_aligned] do
    let axioms ← collectAxioms name
    unless axioms.all standard.contains do
      throwError "Standard-axiom boundary failed: {name}: {axioms}"
    logInfo m!"Standard-axiom boundary PASS: {name}: {axioms.size}"
  let sourceBoundary ← collectAxioms ``question_push_sources
  let frameBoundary ← collectAxioms ``mapQuestionFrame_of_step
  let matchedBoundary ← collectAxioms ``rebuilt_matched_question_push
  unless matchedBoundary.all (fun a => standard.contains a ||
      sourceBoundary.contains a || frameBoundary.contains a) do
    throwError "Matched factory introduced an axiom beyond its inherited producers"
  logInfo m!"Inherited matched-factory boundary PASS: {matchedBoundary.size}"
  let inherited ← collectAxioms
    `L4YAML.Proofs.Serialization.TraceOf.StreamBridge.FlowAt.step
  for name in #[``RebuiltQuestionFlow.step,``RebuiltQuestionFlow.close] do
    let axioms ← collectAxioms name
    unless axioms.all (fun a => standard.contains a || inherited.contains a) do
      throwError "Flow fold boundary exceeded: {name}: {axioms}"
    logInfo m!"Inherited flow-fold boundary PASS: {name}: {axioms.size}"
  let paid := `RebuiltNestedFixture.originalAncestorPaysEOF
  let used ← dependencyClosure paid
  for required in #[
      ``rebuilt_matched_question_push,``RebuiltQuestionFlow.of_aligned,
      ``RebuiltQuestionFlow.step,``RebuiltQuestionFlow.close,
      ``Owner.preprocessOriginal,``Owner.scanValueOriginal,``Owner.contentOriginal,
      `RebuiltNestedFixture.nonemptyAncestor] do
    unless used.contains required do
      throwError "Disconnected claimed dependency: {required}"
  for forbidden in #[
      `FrozenRootQuestionFixture.keyBody,`FrozenRootQuestionFixture.traceKeyBody,
      `FrozenRootQuestionFixture.retainedOwnerPays,
      `AlignedFlowOpeningFixture.emptyClosed,`AlignedFlowOpeningFixture.actualContent,
      `OwnerMapPrefixFixture.allOwnersAtH,`FlowKeyFromCloseFixture.ownerPays] do
    if used.contains forbidden then
      throwError "Disallowed preconstructed witness dependency: {forbidden}"
  let axioms ← collectAxioms paid
  if axioms.contains ``sorryAx then throwError "sorryAx in concrete payment"
  logInfo m!"Connected nested original-ancestor EOF PASS: {used.toList.length} dependencies; {axioms.size} axioms"
  let mut replayed : Nat := 0
  for claim in axioms do
    unless standard.contains claim do
      unless ← L4YAML.replayBooleanAxiom claim do
        throwError "Independent closed-Boolean replay failed: {claim}"
      replayed := replayed+1
  logInfo m!"Independent concrete-payment axiom replay PASS: {replayed}/{replayed}; no unvalidated axioms"
  for name in #[``Owner.valueLines,``FrozenRootQuestion.marked_le] do
    let claims ← collectAxioms name
    unless claims.all standard.contains do
      throwError "Strict consumer adapter exceeded standard foundations: {name}"
    logInfo m!"Strict consumer adapter standard boundary PASS: {name}: {claims.size}"
  let consumer := `RebuiltValuePackFixture.currentValuePack
  let consumerUsed ← dependencyClosure consumer
  for required in #[``RebuiltQuestionFlow.close_valuePack,``Owner.valueLines,
      ``rebuilt_matched_question_push,``RebuiltQuestionFlow.close] do
    unless consumerUsed.contains required do
      throwError "Disconnected strict-consumer producer: {required}"
  let consumerClaims ← collectAxioms consumer
  let mut consumerReplays : Nat := 0
  for claim in consumerClaims do
    unless standard.contains claim do
      unless ← L4YAML.replayBooleanAxiom claim do
        throwError "Strict consumer replay failed: {claim}"
      consumerReplays := consumerReplays+1
  logInfo m!"Connected exact h_vpack payload PASS: raw={consumerClaims.size}; replay={consumerReplays}/{consumerReplays}"
