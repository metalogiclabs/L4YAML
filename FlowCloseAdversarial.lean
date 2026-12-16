import L4YAML.Scanner.Scanner
open L4YAML L4YAML.Scanner

-- Prospective adversarial instantiation for FramesColonGap.flowClose -> IffGap.trace.
-- Standalone runner avoids waiting for target proof compilation before the test.
def main : IO Unit := do
  let mut reached := 0
  let mut vacuous := 0
  for text in ["", "]", "}", "[]", "{}", "[[]]", "{]", "[}", "\n]", "\r]", "\r\n}", " ]", ",", "a", ":", "---"] do
    for depth in [0, 1, 2] do
      for stack in [#[], #[true], #[false], #[true, false]] do
        for off in [0, 1, 2] do
          for lim in [0, 1, text.utf8ByteSize, text.utf8ByteSize + 2] do
            for col in [0, 1, 2] do
              for allowed in [false, true] do
                let s : ScannerState := { (ScannerState.mk' text) with
                  flowLevel := depth, flowStack := stack, offset := off,
                  inputEnd := lim, col := col, simpleKeyAllowed := allowed }
                match scanNextToken s with
                | .ok (some t) =>
                  if 0 < s.flowLevel && t.flowLevel == 0 then
                    reached := reached + 1
                    if t.col == 0 then
                      throw (IO.userError s!"REFUTED text={repr text} depth={depth} off={off} end={lim} col={col} allowed={allowed}")
                  else vacuous := vacuous + 1
                | _ => vacuous := vacuous + 1
  if reached == 0 then throw (IO.userError "No positive-flow to zero-flow witnesses")
  IO.println s!"FLOWCLOSE_GRID reached={reached} failed_hypothesis={vacuous} refuted=0"
