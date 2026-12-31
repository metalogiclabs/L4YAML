module

public import L4YAML.Output.EventsIx
public import Tests.SuiteRunner.Meta
public meta import Tests.SuiteRunner.Meta
public meta import L4YAML.Output.EventsIx

@[expose] public section Blanket

/-!
# Event / error structural scorer

Runs L4YAML's event emitter (`L4YAML.Events.streamToEvents`) over every
yaml-test-suite case and compares the emitted event stream against the test's
expected `tree:` — the same structural check the
[YAML matrix](https://matrix.yaml.info) applies to every processor.  This is
strictly stronger than the accept/reject check in `SuiteRunner/Main.lean`, which
only asks whether parsing succeeds.

Outcomes:

* `event-pass`   — valid test, emitted events match the expected tree
* `event-diff`   — valid test, parsed but the events differ
* `event-reject` — valid test, but the parser errored (false negative)
* `error-ok`     — error test, the parser errored as required
* `error-miss`   — error test, but the parser accepted it (false positive)
* `skip-empty`   — empty YAML input (no events to compare)

Usage: `l4yaml-eventscore [--details <file>] [--all-13] [--indexed] [--gate]`
-/

open L4YAML
open Tests.SuiteRunner

/-- Drop leading spaces from a line (the yaml-test-suite `tree:` field indents
    events for readability; the canonical event stream is flat). -/
def leftTrim (s : String) : String :=
  String.ofList (s.toList.dropWhile (· == ' '))

/-- Normalize an event stream to a list of non-empty, left-trimmed lines. -/
def normEvents (s : String) : List String :=
  (s.splitOn "\n").map leftTrim |>.filter (fun l => !l.isEmpty)

/-- Read every `.yaml` file in the suite `src/` directory, sorted by id. -/
def readSrc (suiteDir : String) : IO (Array (String × String)) := do
  let entries ← System.FilePath.readDir (suiteDir ++ "/src")
  let mut files : Array (String × String) := #[]
  for entry in entries do
    if entry.path.extension == some "yaml" then
      let content ← IO.FS.readFile entry.path
      files := files.push (entry.path.fileStem.getD "??", content)
  return files.insertionSort (fun a b => a.1 < b.1)


def main : IO Unit := do
  let mut count := 0
  let mut diffs := 0
  for (id,content) in ← readSrc "yaml-test-suite" do
    let cs := parseTestFile id content
    for tc in cs do
      count := count + 1
      let dir := "yaml-test-suite/data/" ++ id ++ (if cs.size == 1 then "" else "/" ++ (if cs.size > 10 then "0" else "") ++ (if tc.variant < 10 then "0" else "") ++ toString tc.variant)
      if !(← System.FilePath.pathExists (dir ++ "/in.yaml")) then
        IO.println s!"AUDIT missing {dir}"
        diffs := diffs + 1
        continue
      let yaml ← IO.FS.readFile (dir ++ "/in.yaml")
      let fail ← System.FilePath.pathExists (dir ++ "/error")
      let tree ← if fail then pure "" else IO.FS.readFile (dir ++ "/test.event")
      let inp := unescapeTestYaml tc.yaml
      let wrong := !fail && normEvents tree != normEvents (unescapeTestYaml tc.tree)
      if inp != yaml || fail != tc.expectFail || wrong then
        if diffs < 20 then IO.println s!"AUDIT mismatch {dir} tree={wrong} fail={fail != tc.expectFail} {repr inp} vs {repr yaml}"
        diffs := diffs + 1
  IO.println s!"AUDIT fixtures={count} mismatches={diffs}"
  unless count == 402 && diffs == 0 do throw (IO.userError "fixture mismatch")
end Blanket
