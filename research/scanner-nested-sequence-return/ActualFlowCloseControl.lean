import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/- Before proving the universal physical close fact, test actual execution
   at fuel0/1/2,empty/sequence/mapping/nested/eventful/unicode inputs.
   Prediction: every actual positive→zero step consumed ] or };both
   indicators and nested outer closes occur. No grammar/owner fixture. -/
def main : IO Unit := do
  let inputs := ["[]","{}","[[]]","[{a: [&p x]}]","[é]","{a: [x]}",
    "? - [&a a]: b\n: c\n","?\n  - {a: &b b}: c\n: d\n"]
  let mut closes : Nat := 0
  let mut sequences : Nat := 0
  let mut mappings : Nat := 0
  for input in inputs do
    unless (scan input).isOk do throw (IO.userError s!"control refused:{repr input}")
    for fuel in [0,1,2,(input.utf8ByteSize+1)*4] do
      let mut sc := scanSeed input
      let mut observed : Nat := 0
      for _ in List.range fuel do
        match scanNextToken sc with
        | .error error => throw (IO.userError s!"accepted control step failed:{repr error}")
        | .ok none => break
        | .ok (some after) =>
          if sc.flowLevel>0 && after.flowLevel==0 then
            observed := observed+1
            match after.peekBack? with
            | some ']' => if fuel>2 then sequences := sequences+1
            | some '}' => if fuel>2 then mappings := mappings+1
            | other => throw (IO.userError s!"nonclosing back-character:{repr input}:{repr other}")
          sc := after
      IO.println s!"actual-close-control:input={repr input};fuel={fuel};outer_closes={observed}"
      if fuel>2 then closes := closes+observed
  IO.println s!"Actual flow close control:inputs={inputs.length};budgets=32;closes={closes};sequence={sequences};mapping={mappings}"
  unless inputs.length==8 && closes==8 && sequences==5 && mappings==3 do
    throw (IO.userError "physical close prediction failed")
