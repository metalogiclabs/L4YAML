import L4YAML.Proofs.Coupling.StructureCoupling
open L4YAML L4YAML.Scanner
namespace PropertyReadControl
def tags : List String := ["! x","!!str x","!local x","!h!suffix x","!<tag:example.org,2026:x> x"]
def names : List (String × Bool) := [("&λ🙂 x",true),("*name x",false),("&name\r\n x",true)]
def passed : Bool := tags.all (fun input => match scanTag (ScannerState.mk' input) with
  | .ok ending => ending.line == 0 && ending.peek? == some ' '
  | .error _ => false) && names.all (fun (input,anchor) => match scanAnchorOrAlias (ScannerState.mk' input) anchor with
  | .ok ending => ending.line == 0
  | .error _ => false)
example : passed = true := by native_decide
example : (match scanTag (ScannerState.mk' "!<>") with | .error _ => true | .ok _ => false) = true := by native_decide
example : (match scanAnchorOrAlias (ScannerState.mk' "&") true with | .error _ => true | .ok _ => false) = true := by native_decide
end PropertyReadControl
def main : IO Unit := do
  for input in PropertyReadControl.tags do
    match scanTag (ScannerState.mk' input) with
    | .ok ending => IO.println s!"tag {repr input}: offset={ending.offset},line={ending.line},peek={repr ending.peek?}"
    | .error err => throw (IO.userError s!"tag error: {repr err}")
  for (input,anchor) in PropertyReadControl.names do
    match scanAnchorOrAlias (ScannerState.mk' input) anchor with
    | .ok ending => IO.println s!"name {repr input}: offset={ending.offset},line={ending.line},peek={repr ending.peek?}"
    | .error err => throw (IO.userError s!"name error: {repr err}")
  unless PropertyReadControl.passed do throw (IO.userError "property controls failed")
  IO.println "Eight actual tag/anchor/alias controls and two malformed controls PASS"
