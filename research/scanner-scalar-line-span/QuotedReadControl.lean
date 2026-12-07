import L4YAML.Proofs.Production.ScalarProduction
open L4YAML L4YAML.Scanner
namespace QuotedReadControl
def single : List (String × Nat) := [("'a''b'",0),("'λ\r\n b'",1),("'a\n \n b'",2)]
def double : List (String × Nat) := [("\"a\\n\"",0),("\"λ\n b\"",1),("\"a\\\r\n b\"",1)]
def passed : Bool :=
  single.all (fun (input,line) => match scanSingleQuoted (ScannerState.mk' input) with
    | .ok ending => ending.line == line && ending.peek? == none
    | .error _ => false) &&
  double.all (fun (input,line) => match scanDoubleQuoted (ScannerState.mk' input) with
    | .ok ending => ending.line == line && ending.peek? == none
    | .error _ => false)
example : passed = true := by native_decide
end QuotedReadControl
def main : IO Unit := do
  for (input,line) in QuotedReadControl.single ++ QuotedReadControl.double do
    let state := ScannerState.mk' input
    let result := if state.peek? == some '\'' then scanSingleQuoted state else scanDoubleQuoted state
    match result with
    | .ok ending => IO.println s!"{repr input}: line={ending.line},expected={line},offset={ending.offset},peek={repr ending.peek?}"
    | .error err => throw (IO.userError s!"quoted control error: {repr err}")
  unless QuotedReadControl.passed do throw (IO.userError "quoted controls failed")
  IO.println "Six actual quoted-scalar controls PASS"
