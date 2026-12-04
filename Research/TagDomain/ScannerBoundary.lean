import L4YAML.Parser.Composition
import L4YAML.Parser.IndexedComposition
import L4YAML.Output.Dump
open L4YAML L4YAML.Scanner L4YAML.Dump

private def direct (s : String) : Bool :=
  (scanTag { input := s, inputEnd := s.utf8ByteSize }).isOk
private def directIx (s : String) : Bool :=
  (Scanner.Indexed.ScannerStateIx.scanTagIx (input := s)
    { cursor := L4YAML.Indexed.IxCursor.start s }).isOk
private def rejected (s : String) : Bool :=
  match TokenParser.parseYaml s, TokenParser.Indexed.parseYamlIx s with
  | .error (.malformedUriEscape ..), .error (.malformedUriEscape ..) => true
  | _, _ => false
private def bothAccept (s : String) : Bool :=
  (TokenParser.parseYaml s).isOk && (TokenParser.Indexed.parseYamlIx s).isOk
private def forms := ["!<a%zz> v", "!!a%2 v", "!a%G1 v", "!<a%> v"]
#guard forms.all (fun s => direct s && directIx s && rejected s)
#guard ["!<a%2F> v","!!a%20 v","!a%FF v"].all (fun s => direct s && directIx s && bothAccept s)
private def rawTag (s : String) : Option String := do
  let d ← (TokenParser.parseYamlSingleRaw s).toOption
  let .scalar x := d.value | none
  x.tag
#guard tagProperty "a b" = tagProperty "a%20b"
#guard rawTag (tagProperty "a b" ++ " v") = some "a%20b"
#guard rawTag (tagProperty "a%2fb" ++ " v") = some "a%2fb"
#guard rawTag (tagProperty "a%2Fb" ++ " v") = some "a%2Fb"
#guard rawTag (tagProperty "a%2fb" ++ " v") != rawTag (tagProperty "a%2Fb" ++ " v")
#guard rawTag (tagProperty "%41" ++ " v") != rawTag (tagProperty "A" ++ " v")
#eval forms.map fun s => (s, direct s, directIx s, rejected s)
