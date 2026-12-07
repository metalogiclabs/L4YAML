import TypedContinuationExecuted
import UpstreamVerdictRefutation
import Lean
open Lean L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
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
  let pure := #[``TypedContinuationLaw.explicit_to_any,``TypedContinuationLaw.to_legacy,
    ``TypedContinuationLaw.from_legacy,``TypedContinuationLaw.conservative,
    ``L4YAML.Proofs.Serialization.TraceOf.DocBridge.TLYamlStream.explicitRoute,
    ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TLYamlStream.extendComments,
    ``TypedContinuationExecuted.firstDoc,``TypedContinuationExecuted.secondDoc,
    ``TypedContinuationExecuted.firstStream,``TypedContinuationExecuted.twoDocTrace]
  let actual := #[``TypedContinuationExecuted.actual_events,``TypedContinuationExecuted.actual_trace,``TypedContinuationExecuted.accepted]
  let negative := #[``P171.iff_refuted,``P171.verdict_refuted]
  let forbidden := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  unless (← constructionClosure ``P171.traceOf_folded).contains forbidden do
    throwError "Original P171 forbidden-construction positive control lost"
  let shape := (← getConstInfo ``TLYamlStream.explicitContinue).type.getUsedConstantsAsSet
  unless shape.contains ``TLExplicitDocument do throwError "New rule lost explicit-document operand"
  if shape.contains ``TLAnyDocument then throwError "New rule admits arbitrary any-document operand"
  let mut replayCache : NameMap Bool := {}
  let mut freshTotal : Nat := 0
  let mut cachedTotal : Nat := 0
  let mut admissionTotal : Nat := 0
  for root in pure ++ actual ++ negative do
    let axioms ← collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in typed continuation"
    if pure.contains root then
      unless axioms.all standard.contains do throwError "Typed continuation standard profile exceeded: {root}: {axioms}"
    let mut replay : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        let admitted ← if let some result := replayCache.find? claim then Pure.pure result else L4YAML.replayBooleanAxiom claim
        if replayCache.contains claim then cachedTotal := cachedTotal+1 else freshTotal := freshTotal+1
        admissionTotal := admissionTotal+1
        replayCache := replayCache.insert claim admitted
        unless admitted do throwError "Typed continuation Boolean admission failed: {root}: {claim}"
        replay := replay+1
    logInfo m!"Typed-continuation profile PASS: {root}; raw={axioms.size}; replay={replay}/{replay}"
  logInfo m!"Typed-continuation admission counts: unique={freshTotal};admissions={admissionTotal};cached={cachedTotal}"
  -- Translation laws compare definitions and the original refutations are
  -- negative controls. They are not permitted on a closed scanner route.
  for root in #[``L4YAML.Proofs.Serialization.TraceOf.DocBridge.TLYamlStream.explicitRoute,
      ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TLYamlStream.extendComments,
      ``TypedContinuationExecuted.twoDocTrace,``TypedContinuationExecuted.actual_trace] do
    let built ← constructionClosure root
    if built.contains forbidden then throwError "Closed typed continuation uses forbidden bare append: {root}"
    unless built.contains ``TLYamlStream.explicitContinue do throwError "Typed rule disconnected: {root}"
    if built.contains ``TypedContinuationLaw.LegacyStream then throwError "Legacy translation used to bypass closed-path guard: {root}"
  logInfo "Typed explicit/comment routes preserve the unchanged constructor ban; original P171 still triggers it."
  logInfo "Bidirectional legacy equivalence proves no new traces; concrete two-document trace matches actual scan events. Universal R2/B/BF/ScanTraceGap remain OPEN."
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TokenEvents
 def main : IO Unit := do
  let inputs : List (String × Nat) := [("",0),("# comment\n",0),("\uFEFF# comment\n",0),("---\n",1),
    ("---\n---\n",2),("---\n---\n---\n",3),("a\n--- b\n",1),
    ("--- a\n--- b\n",2),("--- a\n...\n--- b\n",2),("--- a\n--- b\n# tail\n",2),
    ("--- a\r\n--- b\r\n",2)]
  let mut count := 0
  for (input,wanted) in inputs do
    match scan input with
    | .error _ => throw (IO.userError s!"valid continuation refused: {repr input}")
    | .ok tokens =>
      let docs := ((tokenEvents tokens).filter fun e => match e with | .beginDocument => true | _ => false).length
      unless docs == wanted && (parseYaml input).isOk do
        throw (IO.userError s!"continuation events/parse mismatch: {repr input}")
      count := count+1
  for input in ["[] []","[1] [2]"] do
    unless !(scan input).isOk do throw (IO.userError "bare adjacent flow nodes unexpectedly accepted")
  IO.println s!"Typed continuation control: valid_inputs={count}; scanner/parser/event_count_matches={count}; invalid_bare_adjacencies_refused=2; correct_routes_without_legacy_append=2; original_negative_control_retained=1"
