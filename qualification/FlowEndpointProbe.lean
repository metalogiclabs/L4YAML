import FlowStopProbe
import TypedStackSpan
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.TypedFlowClosure

def stops (ts : Array (Positioned YamlToken)) (i fuel : Nat) : Option (Bool × Nat) :=
  let p : ParseState := {tokens := ts,pos := i}
  match p.peek? with
  | some .flowSequenceStart =>
    match parseFlowSequenceLoop p.advance fuel #[] with
    | .ok (_,q) => some (true,q.pos)
    | _ => none
  | some .flowMappingStart =>
    match parseFlowMappingLoop p.advance fuel #[] with
    | .ok (_,q) => some (false,q.pos)
    | _ => none
  | _ => none

def main : IO Unit := do
  scanProbe
  let mut opens := 0
  let mut returns := 0
  let mut invalid := 0
  let mut dips := 0
  let mut wrongTypes := 0
  for input in inputs do
    if let .ok ts := scanFiltered input then
      for i in List.range ts.size do
        if ts[i]!.val == .flowSequenceStart || ts[i]!.val == .flowMappingStart then
          opens := opens+1
          let floor := flowNesting ts (i+1)
          for fuel in [4*(ts.size-(i+1))+6, 4*ts.size+8] do
            if let some (isSeq,q) := stops ts i fuel then
              returns := returns+1
              if q >= ts.size-1 || ts[q]!.val == .flowEntry || ts[q]!.val == .blockMappingStart ||
                  ts[q]!.val == .blockSequenceStart || flowNesting ts q != floor then
                invalid := invalid+1
              if (List.range' (i+1) (q-i)).any (fun j => flowNesting ts j < floor) then
                dips := dips+1
              if ts[q]!.val != (if isSeq then .flowSequenceEnd else .flowMappingEnd) then
                wrongTypes := wrongTypes+1
                if wrongTypes ≤ 10 then IO.println s!"REFUTER {repr input} at {i} -> {q}"
  let fake : Array (Positioned YamlToken) :=
    #[{val:=.flowSequenceStart,pos:={offset:=0,line:=0,col:=0},endPos:={offset:=0,line:=0,col:=0}},
      {val:=.flowEntry,pos:={offset:=1,line:=0,col:=1},endPos:={offset:=1,line:=0,col:=1}},
      {val:=.flowSequenceEnd,pos:={offset:=2,line:=0,col:=2},endPos:={offset:=2,line:=0,col:=2}}]
  let negative := stops fake 0 0 == some (true,1)
  IO.println s!"opens={opens} successfulLoopReturns={returns} invalidInterior={invalid} floorDips={dips} closeRefuters={wrongTypes} zeroFuelControl={negative}"
  if invalid+dips+wrongTypes != 0 || !negative then throw (IO.userError "refuted")
