import L4YAML.Output.Events
import Tests.SuiteRunner.Meta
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

/-- 1.3-specific tests whose 1.2.2 tree we still handle (see SuiteRunner/Main). -/
def yaml13Include : List String := ["6VJK", "7T8X", "MJS9", "M9B4"]


def main : IO Unit := do
  IO.FS.createDirAll "corpus"
  for (id, content) in ← readSrc "yaml-test-suite" do
    for t in parseTestFile id content do
      let y := unescapeTestYaml t.yaml
      let is13 := t.tags.any (fun k => k == "1.3-err" || k == "1.3-mod")
      if y.isEmpty || (is13 && !yaml13Include.contains id) then continue
      let prefix := s!"corpus/{id}-{t.variant}"
      let got := Events.streamToEvents y
      IO.FS.writeFile (prefix ++ ".in") y
      IO.FS.writeFile (prefix ++ ".ref") (String.intercalate "\n" (normEvents (unescapeTestYaml t.tree)) ++ "\n")
      let result := match got with
        | .ok ev => String.intercalate "\n" (normEvents ev) ++ "\n"
        | .error _ => "ERROR\n"
      IO.FS.writeFile (prefix ++ ".out") result
      let raw := (TokenParser.parseYamlRaw y).isOk
      let full := (TokenParser.parseYaml y).isOk
      let equal := normEvents result == normEvents (unescapeTestYaml t.tree)
      IO.println s!"ROW {id}-{t.variant} {!t.expectFail} {full} {raw} {got.isOk} {equal}"
      if !t.expectFail && !equal then IO.println s!"DIFF {id}-{t.variant} {t.name} {repr y}"
