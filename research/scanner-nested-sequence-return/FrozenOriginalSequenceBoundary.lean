import FrozenOriginalSequence
import ImplicitFlowEventBoundary
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CursorSpan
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
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  let roots := #[``OriginalSequencePending.freeze,``FrozenOriginalSequence.transport,
    ``FrozenOriginalSequence.flow_step,``FrozenOriginalSequence.flow_path]
  let bad := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains bad do throwError "Original forbidden-construction control lost"
  let shape := (← getConstInfo ``FrozenOriginalSequence.mk).type.getUsedConstantsAsSet
  for required in #[``SeqSlotPair,``SeqTraceRetain,``MappingSourcePairs,``KeyFrames,``TResumeFrames,
      ``sequenceFramePath,``ScannerState.indents,``ScannerState.input,``Fin] do
    unless shape.contains required do throwError "Frozen original current source/open hole link lost:{required}"
  for forbidden in #[``True,``DocBridge.TSLYamlStream,``TPendingNode] do
    if shape.contains forbidden then throwError "Changing cursor/event park copied into frozen original hole:{forbidden}"
  for root in roots do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in frozen original sequence"
    let mut replay : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless (← L4YAML.replayBooleanAxiom claim) do throwError "Frozen original sequence Boolean replay failed:{root}:{claim}"
        replay := replay+1
    if (← constructionClosure root).contains bad then throwError "Forbidden bare append in original frozen transport"
    logInfo m!"Frozen-original-sequence profile PASS:{root};raw={axioms.size};replay={replay}/{replay}"
  let frozen ← dependencyClosure ``OriginalSequencePending.freeze
  for required in #[``OriginalSequencePending.original_source,``OriginalSequencePending.route,
      ``SeqSlotPair,``SeqTraceRetain] do
    unless frozen.contains required do throwError "Single original pending source disconnected:{required}"
  let path ← dependencyClosure ``FrozenOriginalSequence.flow_path
  for required in #[``FrozenOriginalSequence.transport,``flow_close_original_rows,
      ``FlowClosePath.source_motion,``SeqSlotPair.reindex,``SeqTraceRetain.reindex,``sequenceFramePath_reindex] do
    unless path.contains required do throwError "Actual arbitrary flow path/current original identity disconnected:{required}"
  logInfo "Original root/slot/both open outer routes and BEFORE-key assurance prefix freeze over arbitrary actual first-close paths."
  logInfo "Current actual flow cursor/new event delta belong to FlowAt;they are not erased or copied into frozen metadata."
  logInfo "Local candidate;actual opening/close thaw into event-bearing implicit map and universal B/BF remain OPEN."
