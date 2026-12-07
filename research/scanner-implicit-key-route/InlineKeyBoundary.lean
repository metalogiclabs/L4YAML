import ImplicitKeyOpeningFixture
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Proofs.Serialization.TraceOf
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
  for name in #[``no_comments_at_inline_colon,``FlowRoute.of_inline_sequence_key,
      `ImplicitKeyOpeningFixture.futureSequence,`ImplicitKeyOpeningFixture.route] do
    let axioms ← collectAxioms name
    unless axioms.all standard.contains do throwError "Inline key route exceeded standard foundations: {name}: {axioms}"
    logInfo m!"Inline key route standard boundary PASS: {name}: raw={axioms.size}"
  let root := `ImplicitKeyOpeningFixture.underRunOpeningProduced
  let used ← dependencyClosure root
  for required in #[``FlowAt.open_from_route,``FlowRoute.of_inline_sequence_key,
      `ImplicitKeyOpeningFixture.futureSequence,`ImplicitHistoryFixture.advancedSourceS,
      `ImplicitHistoryFixture.actualUnderRun,`ImplicitHistoryFixture.acceptedFuture] do
    unless used.contains required do throwError "Disconnected under-run opening: {required}"
  let built ← constructionClosure root
  let forbidden := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  let control ← constructionClosure ``P171.traceOf_folded
  unless control.contains forbidden do throwError "Forbidden construction control failed"
  if built.contains forbidden then throwError "Under-run opening uses bare-document append"
  let axioms ← collectAxioms root
  if axioms.contains ``sorryAx then throwError "sorryAx in under-run opening"
  let mut replays : Nat := 0
  for claim in axioms do
    unless standard.contains claim do
      unless ← L4YAML.replayBooleanAxiom claim do throwError "Under-run opening Boolean replay failed: {claim}"
      replays := replays+1
  logInfo m!"Actual accepted under-run opening with original source PASS: raw={axioms.size}; replay={replays}/{replays}; dependencies={used.toList.length}"
  logInfo "Fixed future sequence is kernel-written. Universal future-key production, post-close key route and general OpenUnderRun/Finished remain OPEN. No universal root retired."
