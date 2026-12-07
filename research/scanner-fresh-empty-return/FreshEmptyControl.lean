import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
namespace FreshEmptyControl
def inputs : List String := ["a: [b]\n: c","a: {b: c}\n: d","a: [[b],{c: d}]\n: e","a: [&x b,*x]\n: c","a: [b]\r\n: c"]
def firstClose : Nat → ScannerState → Option ScannerState
  | 0, _ => none
  | n+1, before => match scanNextToken before with
    | .ok (some after) => if before.flowLevel > 0 && after.flowLevel == 0 then some after else firstClose n after
    | _ => none
def observe (input : String) : Bool :=
  (scan input).isOk && match firstClose 100 (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed input) with
  | none => false
  | some closed => match scanNextToken_preprocess closed with
    | .ok (some (prep,':')) =>
      prep.simpleKey.possible && prep.simpleKey.pos == prep.currentPos &&
      !(prep.simpleKey == closed.simpleKey) && prep.currentIndent == 0 &&
      (scanNextToken closed).isOk && (scanValue prep).isOk
    | _ => false
example : inputs.all observe := by native_decide
end FreshEmptyControl
def main : IO Unit := do
  for input in FreshEmptyControl.inputs do
    IO.println s!"{repr input}: accepted/fresh/same-original-row/full-colon={FreshEmptyControl.observe input}"
  unless FreshEmptyControl.inputs.all FreshEmptyControl.observe do throw (IO.userError "fresh empty-key control failed")
  IO.println "Five actual accepted completed-value/fresh-empty-key return controls PASS"
