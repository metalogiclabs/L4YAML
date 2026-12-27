import L4YAML.Output.EventsIx
import Tests.TraceEnum
import L4YAML.Output.Events
open L4YAML Tests.TraceEnum
def labelled : List (String × String) := [
  ("orig", ": [a\n\t#\n ]"),
  ("valid", "%TAG ! !foo\n--- !bar v"),
  ("duplicate-anchor", "[&a x, &a y, *a]"),
  ("alias-before", "[*a, &a x]"),
  ("alias-reset", "&a x\n--- *a"),
  ("tag-reset", "%TAG !m! tag:x:\n--- !m!t a\n--- !m!t b"),
  ("bad-handle", "%TAG !a~! tag:x:\n--- a"),
  ("missing-space", "%TAG !e!tag:x:\n--- x"),
  ("empty-handle", "%TAG !e! \n--- x"),
  ("dup-key", "k: 1\nk: 2\n"),
  ("alias-cross", "&a 1\n...\n--- *a\n"),
  ("nul", "x\x00y"),
  ("nel", "a\u0085b"),
  ("bad-control", "a\x7fb"),
  ("escaped-control", "\"\\x7F\""),
  ("bad-escape", "\"\\q\""),
  ("reserved", "@foo"),
  ("doc-mid", "a\n---b"),
  ("bom", "a\uFEFFb"),
  ("nbsp", "a: hi"),
  ("comment", "a#b"),
  ("quote-fold", "\"a\n b\"")]
def obs (i : String) : IO Unit := do
  let raw := (TokenParser.parseYamlRaw i).isOk
  let ok := (TokenParser.parseYaml i).isOk
  let m := (Events.streamToEvents i).toOption
  let x := (Events.streamToEventsIx i).toOption
  let ts := traces i
  IO.println s!"CONTROL {repr i} raw={raw} ok={ok} trace={ts.length} wf={!ts.isEmpty && ts.all wf} ix={x == m} {repr m}"
def main : IO Unit := do
  for (_,i) in labelled do obs i
  for i in (["- |\n\t"," -\n---","[a\n:]",">\n #\n-","|\n \nx","?\n :","k: &a\n&b :\n c\n","k: &a\n!t :\n c\n","k: !t\n&b :\n c\n","k: &a\n &b :\n  c\n","k: &a # c\n&b :\n c\n","? &a\n&b :\n c\n","  &a\n &b :\n  c\n","k: &a\n&b !t :\n c\n","k: &a\n!t &b :\n c\n","- &a\n!t :\n c\n","?- *x","a\n--- &x\n- *x","*x","!h!x","%TAG !\n---","%TAG !!\n---","%TAG !e!\n---","%TAG !e! tag:example.com,2026:\n--- !e!ok v","[a\n#x\n]","[a\n]","[a\n,b]","[a\n:b]","[a\n b]","[a #x\n]","&a x\n--- *a","[&a x, *a]"] : List String) do obs i
  for pre in ["", ": ", "k: ", "- ", "k:\n  x: "] do
    for br in ["\n", "\r", "\r\n"] do
      for ws in ["", " ", "  ", "\t", " \t", "    "] do
        for gap in ["", "#comment", "\t#comment", "  #comment"] do
          for post in ["]", ",b]", "b]", ": v]", "#c\n    ]", ":z]", "}", "[]]"] do
            let i := pre ++ "[a" ++ br ++ ws ++ (if gap == "" then "" else gap ++ br ++ "    ") ++ post
            let ok := (TokenParser.parseYaml i).isOk
            let m := (Events.streamToEvents i).toOption
            let x := (Events.streamToEventsIx i).toOption
            IO.println s!"PROBE {repr i} {ok} {m.isSome == ok && x == m} {repr m}"
