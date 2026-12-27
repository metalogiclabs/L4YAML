import L4YAML.Parser.Composition
import L4YAML.Parser.IndexedComposition
open L4YAML L4YAML.TokenParser
def main : IO Unit := do
  let lines ← IO.FS.lines "probes.txt"
  let mut failures := 0
  for line in lines do
    let i :: exp :: data := line.splitOn " " | throw (IO.userError "bad probe")
    let s := String.ofList (data.map (fun x => Char.ofNat x.toNat!))
    let a := (parseYaml s).isOk
    let b := (Indexed.parseYamlIx s).isOk
    if a != (exp == "1") || b != a then
      failures := failures + 1
      IO.println s!"{i} {repr s} expected={exp} legacy={a} indexed={b}"
  IO.println s!"probes={lines.size}"
  if failures > 0 then throw (IO.userError s!"{failures} mismatches")
