import Tests.SuiteRunner.Meta
import L4YAML.Output.EventsIx
import L4YAML.Parser.Composition

open Tests.SuiteRunner L4YAML

/-- The suite indents expected events for readability. Never trim scalar tails. -/
def flattenTree (tree : String) : String :=
  let lines := (tree.splitOn "\n").map trimLeft |>.filter (!·.isEmpty)
  unescapeTestYaml (String.intercalate "\n" lines ++ "\n")

def main (args : List String) : IO Unit := do
  let [src, reference] := args | throw (IO.userError "expected source and export directories")
  let mut rows := #[]
  for file in ← System.FilePath.readDir src do
    if file.path.extension != some "yaml" then continue
    let id := file.path.fileStem.getD ""
    let cases := parseTestFile id (← IO.FS.readFile file.path)
    for tc in cases do
      let digits := toString tc.variant
      let width := (toString (cases.size - 1)).length + 1
      let suffix := if cases.size == 1 then "" else "/" ++ String.ofList
        (List.replicate (width - digits.length) '0') ++ digits
      let dir := System.FilePath.mk reference / (id ++ suffix)
      let input := unescapeTestYaml tc.yaml
      let tree := flattenTree tc.tree
      unless input.toUTF8 == (← IO.FS.readBinFile (dir / "in.yaml")) do
        throw (IO.userError s!"{dir}: input mismatch {repr input}")
      unless tree.toUTF8 == (← IO.FS.readBinFile (dir / "test.event")) do
        throw (IO.userError s!"{dir}: tree mismatch {repr tree}")
      unless tc.expectFail == (← (dir / "error").pathExists) do
        throw (IO.userError s!"{dir}: rejection flag mismatch")
      rows := rows.push (dir, input, tree, tc.expectFail)
  unless rows.size == 402 do throw (IO.userError s!"fixture count {rows.size}")
  IO.println "402 fixtures identical"
  let mut rejected := 0
  for (dir, input, tree, fail) in rows do
    let a := Events.streamToEvents input
    let b := Events.streamToEventsIx input
    let expected := if fail then none else some tree
    unless a.toOption == expected && b.toOption == expected do
      throw (IO.userError s!"{dir}: event mismatch {repr a.toOption} {repr b.toOption}")
    for ok in [(TokenParser.parseYaml input).isOk, (TokenParser.Indexed.parseYamlIx input).isOk] do
      if ok == fail then throw (IO.userError s!"{dir}: acceptance mismatch")
    if fail then rejected := rejected + 1
  unless rejected == 94 do throw (IO.userError s!"unexpected rejection count {rejected}")
  IO.println "Both pipelines passed 308 exact events and 94 rejections"
