import Tests.Guards.Proofs.RelaySupplyCensus
open Lean Elab Command L4YAML.Tests.Guards.RelaySupplyCensus
open L4YAML.Proofs.StreamAccum
set_option maxHeartbeats 4000000
run_cmd do
  let env ← getEnv
  let m ← optMap
  let modIdx := env.getModuleIdxFor? ``accum_content_pending
  for (nm, ci) in env.constants.toList do
    if nm.isInternal || env.getModuleIdxFor? nm != modIdx || isMechanism env nm then continue
    let some v := ci.value? (allowOpaque := true) | continue
    let (opts, n) := optBinders ci.type
    if lamDepth v < n then
      let uses := v.getUsedConstants.toList.filter (fun x => m.contains x)
      logInfo m!"{nm} {lamDepth v}/{n} optional {opts.size}, dependencies {uses}"
