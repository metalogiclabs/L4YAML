import L4YAML.Proofs.Coupling.ScannerCoupling
open L4YAML L4YAML.Scanner
namespace PreprocessControl
def cases : List (String × Nat × Nat) :=
  [(" \t#λ🙂\r\n  x",1,2),("#a\n#b\r\n x",2,1),("\r\r\nx",2,0),("  x",0,2)]
def passed : Bool := cases.all fun (input,line,col) =>
  match skipToContent (ScannerState.mk' input) with
  | .ok ending => ending.line == line && ending.col == col && ending.peek? == some 'x'
  | .error _ => false
example : passed = true := by native_decide
-- Original tab-as-indentation candidate is correctly refused.
example : (match skipToContent (ScannerState.mk' "#a\n#b\r\n\tx") with | .error _ => true | .ok _ => false) = true := by native_decide
end PreprocessControl
def main : IO Unit := do
  for (input,line,col) in PreprocessControl.cases do
    match skipToContent (ScannerState.mk' input) with
    | .ok ending =>
      IO.println s!"{repr input}: line={ending.line},col={ending.col},expected=({line},{col}),peek={repr ending.peek?}"
    | .error err => IO.println s!"{repr input}: error={repr err}"
  unless PreprocessControl.passed do throw (IO.userError "preprocessing controls failed")
  IO.println "Four actual preprocessing line/cursor controls and one rejected-indent control PASS"
