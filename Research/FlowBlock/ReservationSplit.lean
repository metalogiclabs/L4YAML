import L4YAML.Parser.Composition
open L4YAML L4YAML.Scanner L4YAML.TokenParser

-- Native discriminator, not a universal proof. Inspect the preprocessed state
-- at the actual intended colon and compare the saved key to the source origin.
def atTarget (target : Nat) (fuel : Nat) (s : ScannerState) : Option (ScannerState × ScannerState) :=
  match fuel with
  | 0 => none
  | n+1 =>
    match scanNextToken_preprocess s with
    | .ok (some (p,c)) =>
      if p.offset == target && c == ':' then some (s,p)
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


-- The full scanner step has more guards than the local dispatcher.
-- Measure fresh reservations separately, rather than classifying them as old keys.
#eval do
  let mut reached := 0
  let mut freshLocal := 0
  let mut freshFull := 0
  let mut freshParse := 0
  let mut oldLocal := 0
  let mut oldFull := 0
  let mut oldParse := 0
  let mut other := 0
  let mut retainedMismatch := 0
  let mut originMismatch := 0
  for pre in prefixes do
    for prop in properties do
      for body in bodies do
        for gap in gaps do
          let key := prop ++ body ++ gap
          let input := pre ++ key ++ ": value"
          let target := (pre ++ key).utf8ByteSize
          match atTarget target 128 ((ScannerState.mk' input).emit .streamStart) with
          | none => pure ()
          | some (before, p) =>
            reached := reached + 1
            let localOk := match scanNextToken_dispatchBlockIndicators p ':' with
              | .ok (some _) => true
              | _ => false
            let fullOk := match scanNextToken before with
              | .ok (some _) => true
              | _ => false
            let parseOk := (parseYamlRaw input).toOption.isSome
            if localOk && p.simpleKey.possible && p.flowLevel == 0 then
              if p.simpleKey.pos.offset == p.offset then
                freshLocal := freshLocal + 1
                if fullOk then freshFull := freshFull + 1
                if parseOk then freshParse := freshParse + 1
              else
                oldLocal := oldLocal + 1
                if fullOk then oldFull := oldFull + 1
                if parseOk then oldParse := oldParse + 1
                if p.simpleKey != before.simpleKey then
                  retainedMismatch := retainedMismatch + 1
                  IO.println s!"RETAINED_MISMATCH {reprStr input}"
                let originOk := p.simpleKey.pos.offset == pre.utf8ByteSize
                let lineOk := p.simpleKey.pos.line == p.line
                let noBreak := !(key.toList.any fun c => c == '\n' || c == '\r')
                if !(originOk && lineOk && noBreak) then
                  originMismatch := originMismatch + 1
                  IO.println s!"ORIGIN_MISMATCH {reprStr input}"
            else if localOk then other := other + 1
  IO.println s!"SPLIT reached={reached} freshLocal={freshLocal} freshFull={freshFull} freshParse={freshParse} oldLocal={oldLocal} oldFull={oldFull} oldParse={oldParse} other={other} retainedMismatch={retainedMismatch} originMismatch={originMismatch}"
  if freshLocal == 0 || oldLocal == 0 then throw (IO.userError "VACUOUS_SPLIT")
  IO.println "FLOW_KEY_RESERVATION_SPLIT_COMPLETE"
