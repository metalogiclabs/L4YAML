import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import L4YAML.Proofs.Scanner.RegisterWitness
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.RegisterWitness

def main : IO Unit := do
  let inputs := ["? [&x a,*x]\n: b\n","?\n  [&x a,*x]\n: b\n",
    "? ? [&x a,*x]\n  : b\n: c\n","?\n  ?\n    [&x a,*x]\n  : b\n: c\n"]
  for input in inputs do
    unless (scan input).isOk do throw (IO.userError "common-family input refused")
    let mut current := scanSeed input
    let mut started := false
    let mut innerSteps : Nat := 0
    let mut closes : Nat := 0
    for _ in List.range ((input.utf8ByteSize+1)*4) do
      match scanNextToken current with
      | .error _ => throw (IO.userError "accepted input refused in control")
      | .ok none => break
      | .ok (some after) =>
        if current.inFlow then innerSteps := innerSteps+1
        if started && current.inFlow && !after.inFlow then
          closes := closes+1
          IO.println s!"Actual first close:inside_steps={innerSteps};marks={markedCols after};assurance={repr (goOut after.tokens.toList [])}"
        if after.inFlow then started := true
        current := after
    unless closes == 1 do throw (IO.userError "wrong first-close count")
  IO.println "Common family execution control:4 accepted;exact nonempty assurance prefix observed before composed-chain proofs. Generic adapter prototype predates this control."
