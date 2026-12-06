import PrefixedNestedFixture
import PrefixedValuePackFixture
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
      if let some info := env.find? name then
        pending := info.getUsedConstantsAsSet.toList ++ pending
  return seen

run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  for name in #[``MapSource.of_root_slot,
      ``PrefixedQuestion.actual_floor,``PrefixedQuestion.marked_le,
      ``PrefixedQuestionFlow.of_aligned] do
    let axioms ← collectAxioms name
    unless axioms.all standard.contains do
      throwError "Generic source boundary exceeded: {name}: {axioms}"
    logInfo m!"Generic standard boundary PASS: {name}: {axioms.size}"
  let inherited ← collectAxioms ``question_push_sources
  let frame ← collectAxioms ``mapQuestionFrame_of_step
  let rootSource ← collectAxioms ``root_question_sources
  for name in #[``root_question_sources_from_slot,``prefixed_matched_question_push,``prefixed_root_question_from_slot] do
    let axioms ← collectAxioms name
    unless axioms.all (fun a => standard.contains a || inherited.contains a || frame.contains a || rootSource.contains a) do
      throwError "Prefixed source factory introduced an additional axiom: {name}: {axioms}"
    logInfo m!"Inherited prefixed-factory boundary PASS: {name}: {axioms.size}"
  for target in #[`PrefixedNestedFixture.originalAncestorPaysEOF,
      `PrefixedValuePackFixture.currentValuePack] do
    let used ← dependencyClosure target
    for required in #[``DocBridge.TSLYamlStream.docStart,
        ``prefixed_root_question_from_slot,``root_question_sources_from_slot,
        ``prefixed_matched_question_push,``PrefixedQuestionFlow.of_aligned,
        ``PrefixedQuestionFlow.step,``PrefixedQuestionFlow.close] do
      unless used.contains required do
        throwError "Disconnected original document-prefix producer: {target}: {required}"
    for forbidden in #[`RebuiltNestedFixture.rootProduced,
        `RebuiltNestedFixture.nestedProduced,`RebuiltNestedFixture.closedOwner,
        `FrozenRootQuestionFixture.keyBody,`AlignedFlowOpeningFixture.actualContent,
        `OwnerMapPrefixFixture.allOwnersAtH,`FlowKeyFromCloseFixture.ownerPays] do
      if used.contains forbidden then
        throwError "Preconstructed semantic witness dependency: {target}: {forbidden}"
    let axioms ← collectAxioms target
    if axioms.contains ``sorryAx then throwError "sorryAx in {target}"
    let mut replayed : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do
          throwError "Independent closed-Boolean replay failed: {target}: {claim}"
        replayed := replayed+1
    logInfo m!"Connected document-prefix boundary PASS: {target}; dependencies={used.toList.length}; raw={axioms.size}; replay={replayed}/{replayed}"
  let consumer ← dependencyClosure `PrefixedValuePackFixture.currentValuePack
  unless consumer.contains ``PrefixedQuestionFlow.close_valuePack && consumer.contains ``Owner.valueLines do
    throwError "Disconnected exact strict payload"
  let payment ← dependencyClosure `PrefixedNestedFixture.originalAncestorPaysEOF
  for required in #[``Owner.preprocessOriginal,``Owner.scanValueOriginal,``Owner.contentOriginal,
      `PrefixedNestedFixture.nonemptyAncestor] do
    unless payment.contains required do
      throwError "Missing original ancestor transport/payment: {required}"
  logInfo "No semantic-witness oracle; exact strict payload and nonempty proper-ancestor EOF payment connected"
