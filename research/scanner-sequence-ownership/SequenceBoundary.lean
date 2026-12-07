import SequenceR2Fixture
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
run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  for name in #[``marked_le_top_row,``SeqSlot.content_original,
      ``SeqSlot.pending_block_pack,``SeqSlot.pending_content_pack] do
    let axioms ← collectAxioms name
    unless axioms.all standard.contains do throwError "Sequence adapter exceeded standard foundations: {name}: {axioms}"
    logInfo m!"Sequence generic standard boundary PASS: {name}: {axioms.size}"
  let inherited ← collectAxioms ``L4YAML.Proofs.StreamAccum.dispatchBlockEntry_full_prod
  for name in #[``ParentSlot.compact_dash_source,``ParentSlot.compact_dash] do
    let axioms ← collectAxioms name
    unless axioms.all (fun a => standard.contains a || inherited.contains a) do
      throwError "Actual dash factory introduced an additional axiom: {name}: {axioms}"
    logInfo m!"Actual dash inherited producer boundary PASS: {name}: {axioms.size}"
  for name in #[`SequenceR2Fixture.strictPendingBlock0,`SequenceR2Fixture.strictPendingContent] do
    let used ← dependencyClosure name
    for required in #[``seed_question_sources_of_next,``ParentSlot.compact_dash,
        ``SeqSlot.pending_block_pack,`SequenceR2Fixture.dashSource] do
      unless used.contains required do throwError "Disconnected original dash-source producer: {name}: {required}"
    for forbidden in #[`RebuiltNestedFixture.originalAncestorPaysEOF,
        `PrefixedNestedFixture.originalAncestorPaysEOF,`FrozenRootQuestionFixture.keyBody,
        `OwnerMapPrefixFixture.allOwnersAtH] do
      if used.contains forbidden then throwError "Old semantic witness in sequence payload: {forbidden}"
    let axioms ← collectAxioms name
    if axioms.contains ``sorryAx then throwError "sorryAx in {name}"
    let mut replayed : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Sequence Boolean replay failed: {name}: {claim}"
        replayed := replayed+1
    logInfo m!"Connected strict sequence R2 payload PASS: {name}; dependencies={used.toList.length}; raw={axioms.size}; replay={replayed}/{replayed}"
  let filled ← dependencyClosure `SequenceR2Fixture.strictPendingContent
  for required in #[``SeqSlot.content_original,``SeqSlot.pending_content_pack,
      ``ContentBridge.content_leaf_at,`SequenceR2Fixture.valueMarked] do
    unless filled.contains required do throwError "Disconnected actual completed item producer: {required}"
  let bare ← dependencyClosure `SequenceR2Fixture.strictPendingBlock0
  unless bare.contains `SequenceR2Fixture.dashMarked do throwError "Empty marked-domain shortcut"
  logInfo "Both exact sequence payloads include an actual live ancestor0; no universal root retirement claimed"
