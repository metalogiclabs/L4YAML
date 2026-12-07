import L4YAML.Proofs.Scanner.ScanStrictCoupling
open L4YAML L4YAML.Scanner
namespace FlowContentControl
def accepted : List String := ["&a x","!local x","!!str x","\"a\n b\"","'a''b'","a\n b"]
def run (content : String) : Except ScanError ScannerState := do
  let opened := scanFlowSequenceStart ((ScannerState.mk' ("["++content++"]")).emit .streamStart)
  match ← scanNextToken_preprocess opened with
  | some (prepared,c) => scanNextToken_dispatchContent prepared c
  | none => .error (.unexpectedChar '?' 0 0)
example : accepted.all (fun input => (run input).isOk) := by native_decide
example : !(run "|\n x").isOk && !(run "*undefined").isOk := by native_decide
end FlowContentControl
def main : IO Unit := do
  for input in FlowContentControl.accepted do
    match FlowContentControl.run input with
    | .ok ending => IO.println s!"{repr input}: line={ending.line},offset={ending.offset},flow={ending.flowLevel},peek={repr ending.peek?}"
    | .error err => throw (IO.userError s!"content error: {repr err}")
  IO.println "Six real opened/preprocessed flow-content arms PASS; block scalar and undefined alias refused"
