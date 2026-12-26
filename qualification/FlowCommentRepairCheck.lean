import L4YAML.Parser.Composition
import L4YAML.Parser.IndexedComposition
import L4YAML.Scanner.Scanner
import L4YAML.Scanner.IndexedDispatch
open L4YAML

def result {α : Type} (x : Except ScanError α) : String :=
  match x with
  | .ok _ => "ok"
  | .error e => e.toString

def cases : List (String × Bool) := [
  (": [a\n\t#\n ]", true),
  (": [a\n \t#\n ]", true),
  (": [a\n\t\n ]", true),
  (": [a\n\t\n\t#\n ]", true),
  (": [a\r\n\t#\r\n ]", true),
  ("x: [a\n\t# c\n  ]", true),
  ("x: [a\n\t\n  , b]", true),
  ("x: {a\n\t\n  : b}", true),
  ("x: [a\n  b]", true),
  ("x: [a\n # c\n  ]", true),
  ("x: [a\n\tb]", false),
  ("x: [a\n\t\n  b]", false),
  ("x: [a\n\t]", false),
  ("x: [\"a\n\t#\n \"]", false),
  ("x: ['a\n\t#\n ']", false)]

def checked := cases.map fun (input,want) =>
  (input, want, result (Scanner.scan input), result (L4YAML.Scanner.Indexed.ScannerStateIx.scanIx input))
#eval checked
#guard checked.all fun (_,want,legacy,indexed) => (legacy == "ok") == want && (indexed == "ok") == want && legacy == indexed
def parsed := cases.map fun (input,want) =>
  (input,want,result (L4YAML.TokenParser.parseYaml input),result (L4YAML.TokenParser.Indexed.parseYamlIx input))
#eval parsed
#guard parsed.all fun (_,want,legacy,indexed) => (legacy == "ok") == want && (indexed == "ok") == want && legacy == indexed

def exactInput := ": [a\n\t#\n ]"
def exactValue := YamlValue.blockMapping #[(YamlValue.plainScalar "", YamlValue.flowSequence #[YamlValue.plainScalar "a"])]

def exactValueOk (parsed : Except ScanError (Array YamlDocument)) : Bool :=
  match parsed with
  | .error _ => false
  | .ok docs => docs.size == 1 && docs[0]!.value == exactValue

#guard exactValueOk (L4YAML.TokenParser.parseYaml exactInput)
#guard exactValueOk (L4YAML.TokenParser.Indexed.parseYamlIx exactInput)

-- A real continuation still folds to one scalar; separator probing must
-- not split it or change its value in either scanner/parser pipeline.
def foldedInput := "x: [a\n  b]"
def foldedValue := YamlValue.blockMapping #[(YamlValue.plainScalar "x", YamlValue.flowSequence #[YamlValue.plainScalar "a b"])]
def foldedValueOk (parsed : Except ScanError (Array YamlDocument)) : Bool :=
  match parsed with
  | .error _ => false
  | .ok docs => docs.size == 1 && docs[0]!.value == foldedValue
#guard foldedValueOk (L4YAML.TokenParser.parseYaml foldedInput)
#guard foldedValueOk (L4YAML.TokenParser.Indexed.parseYamlIx foldedInput)

-- Vary only the trivia. The expected data comes from the same scalar and
-- collection without the trivia, rather than a second scanner's verdict.
def separators : List String := ["\t# comment", "\t", " \t# comment", "\t \t", "\t# comment\n\t", "\t\n\t# comment"]
def separatorLine (nl : String) (s : String) := nl ++ s.replace "\n" nl ++ nl
def sequenceEndings : List (String × Array YamlValue) :=
  [("]", #[YamlValue.plainScalar "a"]), (", b]", #[YamlValue.plainScalar "a", YamlValue.plainScalar "b"])]
def corpus : List (String × YamlValue) :=
  ["\n", "\r\n", "\r"].flatMap fun nl =>
  ["", " ", "  "].flatMap fun indent =>
  separators.flatMap fun trivia =>
  sequenceEndings.map fun (closing, values) =>
    (indent ++ "x: [a" ++ separatorLine nl trivia ++ indent ++ "  " ++ closing,
      YamlValue.blockMapping #[(YamlValue.plainScalar "x", YamlValue.flowSequence values)])
def matchesValue (expected : YamlValue) (p : Except ScanError (Array YamlDocument)) : Bool :=
  match p with
  | .error _ => false
  | .ok docs => docs.size == 1 && docs[0]!.value == expected
def corpusFailures := corpus.filter fun (input,value) =>
  !(matchesValue value (L4YAML.TokenParser.parseYaml input) &&
    matchesValue value (L4YAML.TokenParser.Indexed.parseYamlIx input))
#eval corpus.length
#eval corpusFailures.map Prod.fst
#guard corpusFailures.isEmpty
