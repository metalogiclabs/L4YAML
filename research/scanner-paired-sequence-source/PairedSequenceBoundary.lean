import SeqOpening
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  for root in #[``SeqSlotPair.reindex,``SeqSlotPair.preprocess,``SeqSlotPair.content,
      ``SeqSlotPair.pending_block_pack,``SeqSlotPair.pending_content_pack,
      ``SeqOpening.parent_le_child,``SeqOpening.embed,``SeqOpening.trace_embed,
      ``ParentSlotPair.sequence_source] do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Paired sequence exceeded standard foundations: {root}: {axioms}"
    logInfo m!"Paired original sequence standard profile PASS: {root}; raw={axioms.size}"
  let env ← getEnv
  if let some info := env.find? ``SeqSlotPair then
    if info.type.getUsedConstantsAsSet.contains ``True then throwError "True escape in paired sequence type"
  logInfo "Sequence role retains both whole-source contexts and arbitrary remaining tail, independently of actual row kind; exact existing two sequence R2 payloads reused."
  logInfo "Current-phase universal dash source/opening/row production and live T park remain OPEN; these conditional constructors are a local candidate only. Global B/BF and all3 R2 roots remain OPEN."
