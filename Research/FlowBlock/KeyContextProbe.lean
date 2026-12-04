import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner L4YAML.TokenParser

def walk (fuel : Nat) (s : ScannerState) : IO Unit := do
  IO.println s!"STATE offset={s.offset} line={s.line} col={s.col} flow={s.flowLevel} possible={s.simpleKey.possible} startLine={s.simpleKey.pos.line} endLine={s.simpleKey.endLine} keyCol={s.simpleKey.pos.col} keyOffset={s.simpleKey.pos.offset} keyToken={s.simpleKey.tokenIndex} next={reprStr s.peek?}"
  match fuel with
  | 0 => IO.println "FUEL_EXHAUSTED"
  | n+1 =>
    match scanNextToken s with
    | .ok (some t) => walk n t
    | .ok none => IO.println "EOF"
    | .error e => IO.println s!"STEP_ERROR {reprStr e}"

def casesToProbe : List (String × String × Bool) :=
  [("seq-inline", "[a]: b", true),
   ("seq-empty-inline", "[]: b", true),
   ("seq-empty-break", "[\n]: b", false),
   ("seq-break-before-close", "[a\n]: b", false),
   ("seq-break-between-elements", "[a,\n b]: c", false),
   ("seq-multiline-node", "[a,\n b]", true),
   ("seq-explicit-key", "? [a,\n b]\n: c", true),
   ("seq-colon-next-line", "[a]\n: b", false),
   ("seq-colon-inline-space", "[a] : b", true),
   ("seq-comment-before-close", "[a # note\n]: b", false),
   ("map-inline", "{a: b}: c", true),
   ("map-break", "{a:\n b}: c", false),
   ("map-explicit-key", "? {a:\n b}\n: c", true),
   ("nested-inline", "[[a], {b: c}]: d", true),
   ("nested-break", "[[a],\n {b: c}]: d", false),
   ("property-inline", "&x [a]: b", true),
   ("property-break", "&x [a\n]: b", false),
   ("later-root-inline", "---\na\n...\n---\n[a]: b", true),
   ("later-root-break", "---\na\n...\n---\n[a\n]: b", false)]

#eval do
  for (label, input, expected) in casesToProbe do
    let scanResult := scan input
    let parseResult := parseYamlRaw input
    IO.println s!"CASE {label} expectedGrammar={expected} scan={scanResult.toOption.isSome} parse={parseResult.toOption.isSome}"
    match scanResult with
    | .error e => IO.println s!"SCAN_ERROR {reprStr e}"
    | .ok _ => pure ()
    match parseResult with
    | .error e => IO.println s!"PARSE_ERROR {reprStr e}"
    | .ok docs => IO.println s!"DOCS {docs.size}"
    walk 64 ((ScannerState.mk' input).emit .streamStart)
  IO.println "FLOW_KEY_CONTEXT_PROBE_COMPLETE"
