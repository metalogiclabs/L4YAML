import Lean
import L4YAML.Proofs.Production.StreamAccum
open Lean L4YAML.Proofs.StreamAccum

run_cmd do
  let env ← getEnv
  let writers := [``colon_open_map, ``question_open_map, ``colon_open_map_explicit,
    ``compact_open_map, ``colon_open_map_implicit, ``colon_open_map_props]
  let required := writers ++ [``ValueTail.dash, ``ValueTail.content_back, ``ValueTail.pre_back, ``ValueTail.unwind_back, ``ValueTail.push_walk, ``ValueTail.stamp_marked, ``SavedKey.initial, ``SavedKey.Inv.step, ``SavedKey.Inv.preprocess,
    ``ValueTail.saved_dispatch, ``ValueTail.saved, ``ValueTail.indicator, ``ValueTail.landed]
  let root := ``scan_content_gives_stream_v2
  let some ctor := env.find? ``PendingNode.pendingMapValue | throwError "missing constructor"
  unless ctor.type.getUsedConstants.contains ``L4YAML.Scanner.sameIndentSequenceOpen do
    throwError "missing sequence guard"
  let mut seen : NameSet := {}
  let mut todo := [root]
  let nsScope := `L4YAML.Proofs.StreamAccum
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "absent {n}"
    let some body := ci.value? (allowOpaque := true) | continue
    let deps := body.getUsedConstants
    if n == ``ValueTail.indicator then
      unless deps.contains ``L4YAML.Proofs.Item624.indicator_stack && deps.contains ``L4YAML.Proofs.Item624.stop_at_last do
        throwError "S1 or S2 not consumed"
    if n == ``ValueTail.saved then
      unless deps.contains ``L4YAML.Proofs.Item624.saved_slot && deps.contains ``L4YAML.Proofs.Item624.stop_at_key do
        throwError "S3 or slot not consumed"
    if writers.contains n then
      unless deps.contains ``PendingNode.pendingMapValue do throwError "missing writer {n}"
      if [``colon_open_map_implicit, ``colon_open_map_props].contains n then
        unless deps.contains ``ValueTail.saved_dispatch do throwError "missing saved-key proof in {n}"
    if [``accum_block_on_pendingBlock, ``accum_block_on_pendingBlockContent].contains n then
      unless deps.contains ``ValueTail.stamp_marked && !deps.contains ``block_dispatch_deferred_stamp_offcol do
        throwError "stamp check failed {n}"
    if [``accum_content_on_pendingMapValue_indented, ``accum_content_pending].contains n then
      unless deps.contains ``ValueTail.content_back do throwError "lost relay {n}"
    for d in deps do
      if nsScope.isPrefixOf d then todo := d :: todo
  for n in root :: required do
    unless seen.contains n do throwError "unreached {n}"
    let ax ← Lean.collectAxioms n
    logInfo m!"{n} reached, axioms {ax}"
    let std := #[`propext, `Classical.choice, `Quot.sound]
    let plain := !writers.contains n && n != root
    unless ax.all (fun a => std.contains a || (!plain && a.toString.contains "._native.native_decide.")) do
      throwError "unexpected axiom in {n}"
  logInfo "All six writers reached. Both saved-key writers consume saved_dispatch."
