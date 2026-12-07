import L4YAML.Proofs.Production.ScalarProduction
open L4YAML L4YAML.Scanner
namespace ScalarReadControl
def cases : List (String × Nat × Nat) := [("\nx",1,0),("\r\n λ",1,1),("\n \n x",2,1),("\r\r\nx",2,0)]
def passed : Bool := cases.all fun (input,line,col) =>
  match foldQuotedNewlines (ScannerState.mk' input) with
  | .ok (_,ending) => ending.line == line && ending.col == col
  | .error _ => false
example : passed = true := by native_decide
def escapes : List String := ["n","r","x0A","u000A","U0000000A","N","L","P","t"]
def escapesPassed : Bool := escapes.all fun input =>
  match processEscape (ScannerState.mk' input) with
  | .ok (_,ending) => ending.line == 0
  | .error _ => false
example : escapesPassed = true := by native_decide
end ScalarReadControl
def main : IO Unit := do
  for (input,line,col) in ScalarReadControl.cases do
    match foldQuotedNewlines (ScannerState.mk' input) with
    | .ok (text,ending) => IO.println s!"{repr input}: folded={repr text},line={ending.line},col={ending.col},expected=({line},{col}),peek={repr ending.peek?}"
    | .error err => throw (IO.userError s!"unexpected fold error: {repr err}")
  unless ScalarReadControl.passed do throw (IO.userError "fold controls failed")
  for input in ScalarReadControl.escapes do
    match processEscape (ScannerState.mk' input) with
    | .ok (value,ending) => IO.println s!"escape {repr input}: decoded={repr value},actual line={ending.line},offset={ending.offset}"
    | .error err => throw (IO.userError s!"unexpected escape error: {repr err}")
  unless ScalarReadControl.escapesPassed do throw (IO.userError "escape controls failed")
  IO.println "Four scalar-fold and nine encoded-escape line/cursor controls PASS"
