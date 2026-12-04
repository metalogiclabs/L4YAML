import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner L4YAML.TokenParser

-- Native discriminator, not a universal proof. Inspect the preprocessed state
-- at the actual intended colon and compare the saved key to the source origin.
def atTarget (target : Nat) (fuel : Nat) (s : ScannerState) : Option ScannerState :=
  match fuel with
  | 0 => none
  | n+1 =>
    match scanNextToken_preprocess s with
    | .ok (some (p,c)) =>
      if p.offset == target && c == ':' then some p
      else if p.offset > target then none
      else match scanNextToken s with
           | .ok (some t) => atTarget target n t
           | _ => none
    | _ => none

def prefixes : List String :=
  ["", "# prelude\n", "---\n", "prior: value\n", "- ", "outer:\n  ",
   "- prior: value\n  ", "---\na\n...\n---\n"]
def properties : List String := ["", "&key ", "!local ", "!local &key "]
def bodies : List String :=
  ["[]", "[a]", "{a: b}", "[[a], {b: c}]", "[\"é\", '界']",
   "[a\n]", "[a\r\n]", "[a\r]", "[a # note\n]", "{a:\n b}", "[\"a\\nb\"]"]
def gaps : List String := ["", " ", "\t", "  \t ", "\n", "\r\n"]

#eval do
  let mut total := 0
  let mut acceptedImplicit := 0
  let mut mismatches := 0
  let mut acceptedOther := 0
  let mut parseAccepted := 0
  let mut reached := 0
  for prefix in prefixes do
    for prop in properties do
      for body in bodies do
        for gap in gaps do
          let key := prop ++ body ++ gap
          let input := prefix ++ key ++ ": value"
          let target := (prefix ++ key).utf8ByteSize
          let expectedOffset := prefix.utf8ByteSize
          let parseOk := (parseYamlRaw input).toOption.isSome
          total := total + 1
          if parseOk then parseAccepted := parseAccepted + 1
          match atTarget target 128 ((ScannerState.mk' input).emit .streamStart) with
          | none => pure ()
          | some p =>
            reached := reached + 1
            match scanNextToken_dispatchBlockIndicators p ':' with
            | .ok (some _) =>
              if p.simpleKey.possible && p.flowLevel == 0 then
                acceptedImplicit := acceptedImplicit + 1
                let originOk := p.simpleKey.pos.offset == expectedOffset
                let lineOk := p.simpleKey.pos.line == p.line
                let noBreak := !(key.toList.any fun c => c == '\n' || c == '\r')
                if !(originOk && lineOk && noBreak) then
                  mismatches := mismatches + 1
                  IO.println s!"MISMATCH {reprStr input} origin={p.simpleKey.pos.offset}/{expectedOffset} savedLine={p.simpleKey.pos.line} line={p.line} parse={parseOk}"
              else
                acceptedOther := acceptedOther + 1
                if parseOk then
                  IO.println s!"OTHER_ACCEPTED {reprStr input} flow={p.flowLevel} possible={p.simpleKey.possible} keyOffset={p.simpleKey.pos.offset}"
            | _ => pure ()
  IO.println s!"MATRIX total={total} reached={reached} parseAccepted={parseAccepted} acceptedImplicit={acceptedImplicit} acceptedOther={acceptedOther} mismatches={mismatches}"
  if acceptedImplicit == 0 then throw (IO.userError "VACUOUS_MATRIX")
  IO.println "FLOW_KEY_ORIGIN_MATRIX_COMPLETE"
