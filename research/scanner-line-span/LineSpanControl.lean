import L4YAML.Proofs.Coupling.ScannerCoupling
open L4YAML L4YAML.Scanner
namespace LineSpanControl
def inputs : List String := ["a","λ","🙂"," ","\t","\n","\r","\r\nx",""]
example : (consumeNewline (ScannerState.mk' "\r\nx")).line = 1 ∧
    (consumeNewline (ScannerState.mk' "\r\nx")).offset = 2 ∧
    (consumeNewline (ScannerState.mk' "\r\nx")).peek? = some 'x' := by native_decide
example : ((ScannerState.mk' "λ").advance).line = 0 ∧
    ((ScannerState.mk' "λ").advance).col = 1 ∧
    ((ScannerState.mk' "λ").advance).offset = 2 := by native_decide
-- A raw LF byte skip inside CRLF consumes a break with NO further line
-- increment. The complete consumeNewline operation is the valid unit.
def afterCR := (ScannerState.mk' "\r\nx").advance
def rawSkipLF := {afterCR with offset := (String.Pos.Raw.next afterCR.input ⟨afterCR.offset⟩).byteIdx}
example : rawSkipLF.line = afterCR.line ∧ afterCR.peek? = some '\n' ∧ rawSkipLF.peek? = some 'x' := by native_decide
end LineSpanControl
def main : IO Unit := do
  for s in LineSpanControl.inputs do
    let state := ScannerState.mk' s
    let after := state.advance
    let newline := consumeNewline state
    IO.println s!"{repr s}: advance(offset,line,col)=({after.offset},{after.line},{after.col}); consumeNewline=({newline.offset},{newline.line},{newline.col})"
  IO.println "Raw CRLF LF-skip: no further line increment despite consumed LF; compose at full consumeNewline boundary"
