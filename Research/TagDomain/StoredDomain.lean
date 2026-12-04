import L4YAML.Parser.Composition
import L4YAML.Parser.IndexedComposition
import L4YAML.Output.Dump

open L4YAML L4YAML.TokenParser L4YAML.Dump
namespace StoredDomain

def lexical (cs : List Char) : Bool :=
  cs.all CharPredicates.isUriCharBool && CharPredicates.uriEscapesOk cs

/-- Full classification under empty directive tables, a block-root scalar "v",
    with explicit tags retained. Verbatim is the writer's spelling switch. -/
def predicts (t : String) (verbatim : Bool) : Bool :=
  match t.toList with
  | [] => false
  | '!' :: '!' :: suffix =>
    !verbatim && !suffix.isEmpty && suffix.all CharPredicates.isTagCharBool && lexical suffix
  | '!' :: '<' :: rest =>
    rest.getLast? == some '>' && (String.ofList rest.dropLast).startsWith "!!" &&
      lexical rest.dropLast
  | cs => lexical cs

def tagOf (d : Except ScanError YamlDocument) : Option String := do
  let doc ← d.toOption
  let .scalar s := doc.value | none
  s.tag

def candidateStrings : List String := Id.run do
  let atoms := ["a", "!", "%", "%20", "%2f", "%2F", "%GG", ":", ",", " ", "é", "[", "]", "<", ">", "#", "0"]
  let mut cases := [""]
  for width in [1, 2, 3] do
    let mut words := [""]
    for _ in [:width] do
      words := words.flatMap fun s => atoms.map (s ++ ·)
    cases := words ++ cases
  let wrappers := ["!!", "!x", "!e!x", "tag:yaml.org,2002:int", "!<tag:yaml.org,2002:int>", "", "!"]
  return (cases.flatMap (fun s => [s, "!" ++ s, "!!" ++ s, "!<" ++ s ++ ">"]) ++ wrappers).eraseDups

def main : IO Unit := do
  let xs := candidateStrings
  let mut total := 0
  let mut exact := 0
  let mut wrong := 0
  for t in xs do
    for v in [false,true] do
      let written := dump (.scalar {content := "v", style := .plain, tag := some t})
        {plainCoreScalars := false, verbatimTags := v}
      let l := tagOf (parseYamlSingleRaw written)
      let i := tagOf (Indexed.parseYamlSingleRawIx written)
      total := total + 2
      if l == some t then exact := exact+1
      if i == some t then exact := exact+1
      if l != i || ((l == some t) != predicts t v) then
        wrong := wrong+1
        if wrong ≤ 12 then IO.println (reprStr (t, v, written, l, i, predicts t v))
  IO.println s!"{xs.length} distinct strings; {total} parser comparisons; {exact} exact; {wrong} prediction/engine disagreements"
  if wrong > 0 then throw (IO.userError "Classification failed")
end StoredDomain
def main := StoredDomain.main
