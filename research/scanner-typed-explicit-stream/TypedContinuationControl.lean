import L4YAML.Proofs.Serialization.TraceOf.Converse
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
  let forbidden := `L4YAML.Proofs.Serialization.TraceOf.TLYamlStream.implicitContinue
  for root in #[``L4YAML.Proofs.Serialization.TraceOf.DocBridge.TLYamlStream.explicitRoute,
      ``L4YAML.Proofs.Serialization.TraceOf.StreamBridge.TLYamlStream.extendComments,``P171.traceOf_folded] do
    unless (← constructionClosure root).contains forbidden do throwError "Changed predecessor continuation reading: {root}"
    logInfo m!"Pre-change blanket guard rejects: {root}"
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
  IO.println s!"Typed continuation control: valid_inputs={count}; scanner/parser/event_count_matches={count}; invalid_bare_adjacencies_refused=2; legacy_unsafe_constructor_readings=3"
