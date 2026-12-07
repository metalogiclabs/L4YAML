import L4YAML.Proofs.Production.ScalarProduction
open L4YAML L4YAML.Scanner
namespace PlainReadControl
def cases : List (String × Nat × Nat) := [("a b",0,3),("a\n  b",1,5),("a\n#comment",0,1),("a\n\n",0,1)]
def passed : Bool := cases.all fun (input,line,offset) =>
  match scanPlainScalar (ScannerState.mk' input) with
  | .ok ending => ending.line == line && ending.offset == offset
  | .error _ => false
example : passed = true := by native_decide
end PlainReadControl
def main : IO Unit := do
  for (input,line,offset) in PlainReadControl.cases do
    match scanPlainScalar (ScannerState.mk' input) with
    | .ok ending => IO.println s!"{repr input}: line={ending.line},offset={ending.offset},expected=({line},{offset}),peek={repr ending.peek?}"
    | .error err => throw (IO.userError s!"plain control error: {repr err}")
  unless PlainReadControl.passed do throw (IO.userError "plain controls failed")
  IO.println "Four actual plain-scalar retained/rolled-back read controls PASS"
