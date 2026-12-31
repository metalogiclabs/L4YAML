import Tests.Guards.Proofs.Section77
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut pending := [``L4YAML.Tests.Guards.Section77.parse_iff_grammar]
  let mut seen : NameSet := {}
  let mut mods : NameSet := {}
  let mut lines := #[]
  repeat
    let n :: rest := pending | break
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i]!
    unless m.toString.startsWith "Tests.Guards.Proofs.Section77" do continue
    let some ci := env.find? n | throwError "missing {n}"
    mods := mods.insert m
    lines := lines.push s!"{m}\t{n}"
    for dep in ci.getUsedConstantsAsSet do
      pending := dep :: pending
  liftIO <| IO.FS.writeFile "used.log" (String.intercalate "\n" lines.toList)
  logInfo m!"proof term uses {lines.size} declarations in {mods.toList.length} modules"
