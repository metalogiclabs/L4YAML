import Tests.TraceEnum
import L4YAML.Output.EventsIx
import L4YAML.Parser.Composition
open L4YAML TokenParser Tests.TraceEnum

def check (label input : String) (expected : Bool) : IO Nat := do
  let a := (parseYaml input).isOk
  let b := (Indexed.parseYamlIx input).isOk
  let c := (parseYamlWithComments input).isOk
  let d := (Indexed.parseYamlWithCommentsIx input).isOk
  let g := (traces input).any wf
  if [a,b,c,d,g].all (· == expected) then return 0
  IO.println s!"DIFF {label} {repr input} expected={expected} actual={a},{b},{c},{d},{g}"
  return 1

def main : IO Unit := do
  let mut bad := 0
  let mut total := 0
  for h in ["!", "!!", "!e!"] do
    for (suffix, expected) in [("",false), (" ",false), ("\t",false), (" !",true),
        (" tag:example.org,2026:",true), ("\t!local",true), (" ,",false), (" [",false),
        (" %20",true), (" %2",false), ("/x",false), (" /x",true)] do
      bad := bad + (← check "tag" ("%TAG " ++ h ++ suffix ++ "\n--- a") expected)
      total := total + 1
  let codes := (List.range 32).filter (fun n => n != 10 && n != 13) ++
    (List.range 33).map (· + 127) ++ [32, 35, 126, 160, 0xD7FF, 0xE000, 0xFEFF, 0xFFFD,
      0xFFFE, 0xFFFF, 0x10000, 0x10FFFF]
  for n in codes do
    let c := String.singleton (Char.ofNat n)
    let valid := n == 9 || (n >= 32 && n <= 126) || n == 133 ||
      (n >= 160 && n <= 0xD7FF) || (n >= 0xE000 && n <= 0xFFFD && n != 0xFEFF) ||
      (n >= 0x10000 && n <= 0x10FFFF)
    for (label, before, after) in [
        ("comment", "#", ""), ("trailing", "a #", "\n"), ("block header", "| #", "\n a\n"),
        ("reserved", "%FOO ", "\n--- a"), ("version", "%YAML 1.2 #", "\n--- a"),
        ("tag tail", "%TAG ! !x #", "\n--- a"), ("flow", "[a, #", "\n b]")] do
      bad := bad + (← check label (before ++ c ++ after) valid)
      total := total + 1
  for y in ["\"#\uFEFF\"", "\"#\\u0001\"", "'#x'", "a#x", "a #x\r\nb: v"] do
    bad := bad + (← check "context" y (y != "a #x\r\nb: v"))
    total := total + 1
  IO.println s!"cases={total} differences={bad}"
  unless bad == 0 do throw (IO.userError "lexical boundary mismatch")
