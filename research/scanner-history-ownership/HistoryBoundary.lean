import ImplicitHistoryFixture
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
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
  for root in #[``MapSource.after_history,``trace_context_after_history,``whites_ending_at_zero] do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "History adapter exceeded standard foundations: {root}: {axioms}"
    logInfo m!"History standard boundary PASS: {root}: {axioms.size}"
  let inherited ← collectAxioms ``L4YAML.Proofs.Serialization.TraceOf.ContentBridge.accum_step_flow_pairK
  let stack ← collectAxioms ``tflowStackK_of_depth0
  let establishedOpening ← collectAxioms ``FlowAt.open_of_facts
  let generic ← collectAxioms ``FlowAt.open_from_route
  unless generic.all (fun a => standard.contains a || inherited.contains a || stack.contains a || establishedOpening.contains a) do
    throwError "Opening adapter introduced an additional axiom: {generic}"
  let mut openingReplays : Nat := 0
  for name in generic do
    unless standard.contains name do
      unless ← L4YAML.replayBooleanAxiom name do throwError "Opening adapter inherited Boolean claim failed: {name}"
      openingReplays := openingReplays+1
  logInfo m!"Opening adapter inherited boundary PASS: raw={generic.size}; replay={openingReplays}/{openingReplays}; concrete key route still OPEN"
  let root := `ImplicitHistoryFixture.pairedHistoryProduced
  let used ← dependencyClosure root
  for required in #[``MapSource.after_history,``trace_context_after_history,
      ``L4YAML.Proofs.StreamAccum.dispatchContent_plainScalar_key_prod,
      ``L4YAML.Proofs.StreamAccum.dispatchBlockValue_full_prod,
      ``comments_of_preprocess_to_zero,``TPendingNode.colon_step,
      `ImplicitHistoryFixture.firstEntryS,`ImplicitHistoryFixture.firstEntryT,
      ``RunReceipt.seed,``RunReceipt.step,`ImplicitHistoryFixture.fullAccepted] do
    unless used.contains required do throwError "Disconnected actual history producer: {required}"
  let constructed ← constructionClosure root
  let negativeControl ← constructionClosure ``P171.traceOf_folded
  let forbiddenArm := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless negativeControl.contains forbiddenArm do
    throwError "Construction gate missed the actual upstream bare-document counterexample"
  logInfo "Forbidden-construction negative control PASS: actual upstream P171 trace is detected"
  for forbidden in #[`L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue,
      `RebuiltNestedFixture.closedOwner,`FlowKeyFromCloseFixture.ownerPays] do
    if constructed.contains forbidden then throwError "Disallowed old witness or bare-document shortcut: {forbidden}"
  let axioms ← collectAxioms root
  if axioms.contains ``sorryAx then throwError "sorryAx in actual paired history source"
  let mut count : Nat := 0
  for name in axioms do
    unless standard.contains name do
      unless ← L4YAML.replayBooleanAxiom name do throwError "History raw Boolean replay failed: {name}"
      count := count+1
  logInfo m!"Connected actual nonempty-entry S/T source and under-run witness PASS: dependencies={used.toList.length}; construction-dependencies={constructed.toList.length}; raw={axioms.size}; replay={count}/{count}"
  logInfo "No after source/native event or key oracle; no bare-document append; no FlowInv payer or universal root retirement claimed"
