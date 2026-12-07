import OriginalSequencePush
import Lean
open Lean L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  for root in #[``KeyFrames.pop,``KeyFrames.substitute,``TResumeFrames.substitute,
      ``SeqSlotPair.item_frames,``SequenceItemContext.item_frames,``SequenceItemContext.route_frames,
      ``rowFrame_width,``sequenceFramePath_top,``sequenceFramePath_push,``RowsFrom.prefix,
      ``sequenceFramePath_prefix,``sequenceFramePath_head,``sequenceFramePath_width,
      ``SequenceTraceOrigins.original_frames,``OriginalSequencePending.fill_context,
      ``OriginalSequencePending.original_source,``OriginalSequencePending.trace_origins] do
    let axioms ← collectAxioms root
    unless axioms.all standard.contains do throwError "Nonstandard original frame law:{root}:{axioms}"
    logInfo m!"Original-frame standard profile PASS:{root};raw={axioms.size}"
  let shape := (← getConstInfo ``OriginalSequencePending.mk).type.getUsedConstantsAsSet
  for required in #[``SeqSlotPair,``SeqTraceRetain,``sequenceFramePath,``KeyFrames,``TResumeFrames,
      ``TPendingNode,``DocBridge.TSLYamlStream,``MappingSourcePairs] do
    unless shape.contains required do throwError "Root/current frame linkage lost:{required}"
  if shape.contains ``SequenceTraceOrigins then throwError "Independent current source assumed in root invariant"
  if shape.contains ``True then throwError "True escape introduced in root invariant"
  let root := ``OriginalSequencePending.actual_push
  let axioms ← collectAxioms root
  if axioms.contains ``sorryAx then throwError "sorryAx in actual root-frame transfer"
  let mut replay : Nat := 0
  for claim in axioms do
    unless standard.contains claim do
      unless ← L4YAML.replayBooleanAxiom claim do throwError "Actual original frame admission failed:{claim}"
      replay := replay+1
  logInfo m!"Original-frame actual profile PASS:{root};raw={axioms.size};replay={replay}/{replay}"
  let mut ty := (← getConstInfo root).type
  while let .forallE _ binder body _ := ty do
    for forbidden in #[``SeqSlotPair,``SeqTraceRetain,``KeyFrames,``TResumeFrames,``SequenceItemContext,
        ``Owner,``TraceOwner,``SBlockIndented,``TBlockIndented,``TLYamlStream,``True] do
      if binder.getUsedConstantsAsSet.contains forbidden then throwError "Actual push caller after-source/grammar escape:{forbidden}"
    ty := body
  logInfo "ONE retained original root and ACTUAL row-derived paired frame path produce the current S/T source and recursive owners."
  logInfo "Initial producer and actual proper nested-dash preservation have no depth bound;arbitrary prefixes/tails retained."
  logInfo "Reader/completed/dedented transfers and total phase coverage still OPEN;all3 global R2/B/BF/ScanTraceGap OPEN;retirements0."
