import L4YAML.Output.Events
import Lean.Data.Json
open L4YAML L4YAML.TokenParser L4YAML.Events

def main (args : List String) : IO Unit := do
  for name in args do
    let s ← IO.FS.readFile name
    let b := (parseYaml s).isOk
    let values := [b, b || s == "*x", b && s != "[&x a, *x]", true,
      b || s == "--- &x a\n--- *x\n", b && s != "[&x a, &x b, *x]",
      b || s == "!h!x v", b && s != "%TAG !h! tag:example.org,2000:\n--- !h!x v",
      b && true, (parseYaml (s.replace "*" "x")).isOk,
      (parseYaml (s.replace "!" "t")).isOk,
      (parseYaml (s.replace "\\" "")).isOk,
      (parseYaml (s.replace "---" "")).isOk,
      (parseYaml (s.replace "&" "x")).isOk,
      (parseYaml (s.replace "..." "")).isOk,
      (parseYaml (s.replace "[" "{")).isOk,
      (parseYaml (s.replace "\n" " ")).isOk]
    IO.println ("ROW " ++ (Lean.toJson values).compress)
