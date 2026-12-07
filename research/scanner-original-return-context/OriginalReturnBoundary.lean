import RootTraceOwnership
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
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
  let pure := #[``CompletedSequenceProduced.original_owners,``Owner.own_value_line,
    ``CompletedSequenceProduced.all_value_lines,``TraceRetain.restrict,``MapTraceRetain.root,
    ``MapTraceRetain.question,``ParentTraceRetain.map,``ParentTraceRetain.sequence,
    ``TraceOwner.colon_return]
  for root in pure ++ #[``seed_question_original_domain,``seed_question_original_trace_parent] do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in original return"
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Original return exceeded standard foundations: {root}: {axioms}"
    let mut replay : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless ← L4YAML.replayBooleanAxiom claim do throwError "Original return replay failed: {root}: {claim}"
        replay := replay+1
    let built ← constructionClosure root
    let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
    unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Bare-append positive control failed"
    if built.contains bad then throwError "Original return constructs bare append: {root}"
    logInfo m!"Original-return profile PASS: {root}; raw={axioms.size}; replay={replay}/{replay}"
  let produced ← dependencyClosure ``seed_question_original_trace_parent
  for required in #[``seed_question_phase,``seed_question_original_domain,``QuestionSourcePairs.parent,
      ``MapTraceRetain.root,``MapTraceRetain.question] do
    unless produced.contains required do throwError "Disconnected actual seed ownership: {required}"
  logInfo "Local CANDIDATE: actual first question produces original trace-return parent; completed sequence produces all original S owners/value lines. Generic trace-retain map/sequence embeddings and colon return compile."
  logInfo "Actual dash/item/deeper/same-row/dedented phase preservation of enriched trace-return provenance remains OPEN. TraceRetain is a proposed invariant component, not an assumed replacement ScanTraceGap and not a universal retirement."
