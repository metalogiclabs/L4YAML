import L4YAML.Output.EventsIx
import L4YAML.Output.Events
import Tests.SuiteRunner.Meta
open L4YAML Tests.SuiteRunner

-- External fixture oracle, decoded independently from pinned 478062b9.
-- Each entry includes variant, tree origin and file-level skip marker.
def examples : List (String × Nat × Nat × Bool × String × String) := [
  ("6HB6", 0, 0, false, "  # Leading comment line spaces are\n   # neither content nor indentation.\n    \nNot indented:\n By one space: |\n    By four\n      spaces\n Flow style: [    # Leading spaces\n   By two,        # in flow style\n  Also by two,    # are neither\n  \tStill by two   # content nor\n    ]             # indentation.\n", "+STR\n+DOC\n+MAP\n=VAL :Not indented\n+MAP\n=VAL :By one space\n=VAL |By four\\n  spaces\\n\n=VAL :Flow style\n+SEQ []\n=VAL :By two\n=VAL :Also by two\n=VAL :Still by two\n-SEQ\n-MAP\n-MAP\n-DOC\n-STR\n"),
  ("96NN", 1, 0, false, "foo: |-\n \tbar", "+STR\n+DOC\n+MAP\n=VAL :foo\n=VAL |\\tbar\n-MAP\n-DOC\n-STR\n"),
  ("DK95", 3, 3, false, " \t\nfoo: 1\n", "+STR\n+DOC\n+MAP\n=VAL :foo\n=VAL :1\n-MAP\n-DOC\n-STR\n"),
  ("F8F9", 0, 0, false, " # Strip\n  # Comments:\nstrip: |-\n  # text\n  \n # Clip\n  # comments:\n\nclip: |\n  # text\n \n # Keep\n  # comments:\n\nkeep: |+\n  # text\n\n # Trail\n  # comments.\n", "+STR\n+DOC\n+MAP\n=VAL :strip\n=VAL |# text\n=VAL :clip\n=VAL |# text\\n\n=VAL :keep\n=VAL |# text\\n\\n\n-MAP\n-DOC\n-STR\n"),
  ("JEF9", 2, 1, false, "- |+\n   ", "+STR\n+DOC\n+SEQ\n=VAL |\\n\n-SEQ\n-DOC\n-STR\n"),
  ("MUS6", 3, 2, false, "%YAML \t 1.1\n---\n", "+STR\n+DOC ---\n=VAL :\n-DOC\n-STR\n"),
  ("MUS6", 4, 2, false, "%YAML 1.1  # comment\n---\n", "+STR\n+DOC ---\n=VAL :\n-DOC\n-STR\n"),
  ("MUS6", 5, 2, false, "%YAM 1.1\n---\n", "+STR\n+DOC ---\n=VAL :\n-DOC\n-STR\n"),
  ("MUS6", 6, 2, false, "%YAMLL 1.1\n---\n", "+STR\n+DOC ---\n=VAL :\n-DOC\n-STR\n"),
  ("ZYU8", 1, 0, true, "%***\n---\n", "+STR\n+DOC ---\n=VAL :\n-DOC\n-STR\n"),
  ("ZYU8", 3, 0, true, "%YAML 1.12345\n---\n", "+STR\n+DOC ---\n=VAL :\n-DOC\n-STR\n")]

def main : IO Unit := do
  let mut failures := 0
  for (id, n, src, skipped, y, ev) in examples do
    let ts := parseTestFile id (← IO.FS.readFile s!"yaml-test-suite/src/{id}.yaml")
    let some tc := ts[n]? | throw (IO.userError id)
    let some origin := ts[src]? | throw (IO.userError id)
    let old := unescapeTestYaml tc.yaml
    let original := (Events.streamToEvents old).toOption
    let prior := String.intercalate "\n" (((unescapeTestYaml origin.tree).splitOn "\n").map (fun s => String.ofList (s.toList.dropWhile (· == ' '))) |>.filter (!·.isEmpty)) ++ "\n"
    let a := (Events.streamToEvents y).toOption
    let b := (Events.streamToEventsIx y).toOption
    IO.println s!"TRIAL {id}-{n} source={src} skip={skipped} equalInput={old == y} oldTreeEmpty={tc.tree.isEmpty} sourceTree={prior == ev} oldOutput={original == some ev} legacy={a == some ev} indexed={b == some ev} raw={(TokenParser.parseYamlRaw y).isOk}"
    if a != some ev || b != some ev || prior != ev then
      failures := failures + 1
      IO.println s!"DETAIL {repr y} expected={repr ev} actual={repr a} ix={repr b}"
  if failures != 0 then throw (IO.userError s!"{failures} differences require investigation")
