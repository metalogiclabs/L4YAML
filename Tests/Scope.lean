import L4YAML.Output.EventsIx
import L4YAML.Parser.Composition
open L4YAML
def main : IO Unit := do
  for n in [1,1022,1023,1024,1025] do
    let k := String.ofList (List.replicate n 'a')
    for (label, pre, post) in [
      ("ordinary","[",": v]"),("nested question","? [",": v]\n: x"),("outer explicit pair","[? [",": v] : x]"),
      ("ordinary nested","[[",": v]]"),("after question","[? x : y, ",": v]"),
      ("flow question","{? x : [",": v]}"),("explicit value","? [x]\n: [",": v]"),
      ("explicit block","? ",": v\n: x"),("outer key","? {k: [",": v]}\n: x"),
      ("two items", "[x, ",": v]"),("nested other","{a: [",": v]}"),
      ("multiline","[", "\n: v]"),("question multiline","? [","\n: v]\n: x"),
      ("flow embedded","? [a, ",": v]\n: x"),("explicit nested multiline","[? [","\n: v] : x]"),
      ("question flow","[? ",": v]"),("bare block","",": v"),("nested block","- ",": v"),
      ("bom","\uFEFF",": v"),("tab","","\t: v"),("alias","[&" ++ k ++ " x, *", " : v]")] do
      let y := pre ++ k ++ post
      let a := (TokenParser.parseYaml y).isOk
      let b := (TokenParser.Indexed.parseYamlIx y).isOk
      let expected := match label with
        | "question flow" => true
        | "multiline" | "question multiline" | "explicit nested multiline" => false
        | "alias" => decide (n + 2 ≤ 1024)
        | "tab" => decide (n + 1 ≤ 1024)
        | _ => decide (n ≤ 1024)
      unless a == expected && b == expected do throw (IO.userError s!"{n} {label} expected {expected}, got {a} {b}")
      IO.println s!"{n} {label} {a} {b}"
