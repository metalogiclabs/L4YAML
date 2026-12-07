import ImplicitMapRows
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.CouplingBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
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
  let root := ``actual_proper_block_leaf_at_or_right
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Original forbidden-construction control lost"
  if (← constructionClosure root).contains bad then throwError "General reader constructs forbidden bare append"
  for pureRoot in #[``scanValue_implicit_rows,``implicit_colon_preserves_original] do
    let pureAxioms ← collectAxioms pureRoot
    unless pureAxioms.all standard.contains do throwError "Implicit geometry/retention standard profile exceeded:{pureRoot}:{pureAxioms}"
    if (← constructionClosure pureRoot).contains bad then throwError "Implicit geometry constructs forbidden bare append"
    logInfo m!"Implicit-geometry profile PASS:{pureRoot};raw={pureAxioms.size};replay=0/0"
  let transported ← dependencyClosure ``implicit_colon_preserves_original
  for required in #[``scanValue_implicit_rows,``SeqSlotPair.reindex,``SeqTraceRetain.reindex,
      ``L4YAML.Proofs.RegisterWitness.scanValue_markedCols] do
    unless transported.contains required do throwError "Actual implicit original-certificate transport lost:{required}"
  let axioms ← collectAxioms root
  if axioms.contains ``sorryAx then throwError "sorryAx in general reader"
  let mut replay : Nat := 0
  for claim in axioms do
    unless standard.contains claim do
      unless (← L4YAML.replayBooleanAxiom claim) do throwError "General reader Boolean admission failed:{claim}"
      replay := replay+1
  let wrapper := ``actual_proper_block_leaf
  let oldAxioms ← collectAxioms wrapper
  unless axioms == oldAxioms do throwError "Exact API compatibility wrapper changed assumption profile"
  unless (← dependencyClosure wrapper).contains root do throwError "Original exact-slot API does not reuse general producer"
  let used ← dependencyClosure root
  for required in #[``ContentBridge.content_leaf_at,``TPendingNode.content_sep_of_preprocess,
      ``actual_leaf_silent,``L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols,
      ``preprocess_indents_at_or_right] do
    unless used.contains required do throwError "General reader actual production disconnected:{required}"
  let mut ty := (← getConstInfo root).type
  while let .forallE _ binder body _ := ty do
    for forbidden in #[``Owner,``TraceOwner,``MapSourcePair,``SeqSlotPair,``MapTraceRetain,``SeqTraceRetain,
        ``KeyFrames,``TResumeFrames,``SBlockIndented,``TBlockIndented,``TLYamlStream,``True] do
      if binder.getUsedConstantsAsSet.contains forbidden then throwError "General reader caller semantic escape:{forbidden}"
    ty := body
  logInfo m!"General-reader profile PASS:{root};raw={axioms.size};replay={replay}/{replay}"
  logInfo "Before slot remains linked;slot column may be ANY position at or right of row floor. Actual reader produces BOTH grammar sides,rows,mark restriction,silent events and cursor."
  logInfo "No caller after-source/owner/grammar or new axiom;original ban/P171 control/native admission policy unchanged."
  logInfo "Actual implicit map row and SAME original paired source/recursive retention are produced;no after-row/source/owner premise."
  logInfo "Implicit saved-key S/T production/open outer route,whole mixed cycle and universal B/BF still OPEN;not independent qualification;global retirements0."
