import TypedFlowClosure
import L4YAML.Parser.TokenParser
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Tests.Guards.TypedFlowClosure

def alphabet : List String := ["x"," ","\n",":","?",",","&x","!t","'x'","[x]","{x: y}"]
def fragments : Nat → List String
  | 0 => [""]
  | n+1 => (fragments n).flatMap fun p => alphabet.map (p ++ ·)

def boundary (q : ParseState) : Bool :=
  q.peek? == some .flowEntry || q.peek? == some .flowSequenceEnd || q.peek? == some .flowMappingEnd

def entry (p : ParseState) (b : Bool) (fuel : Nat) : Option (Nat × ParseState) := do
  if b then
    match p.peek? with
    | some .flowSequenceEnd => none
    | some .key =>
      match parseSinglePairMapping p fuel with
      | .ok (_,q) => some (0,q)
      | _ => none
    | _ =>
      match parseNode p fuel with
      | .ok (_,q) => some (1,q)
      | _ => none
  else
    match p.peek? with
    | some .flowMappingEnd => none
    | some .key =>
      match parseExplicitKey p.advance fuel with
      | .ok (_,r) =>
        match parseFlowMappingValue r fuel #[] "test" with
        | .ok (_,q) => some (2,q)
        | _ => none
      | _ => none
    | _ =>
      match parseNode p fuel with
      | .ok (_,r) =>
        match parseFlowMappingValue r fuel #[] "test" with
        | .ok (_,q) => some (3,q)
        | _ => none
      | _ => none

def main : IO Unit := do
  let mut scans := 0
  let mut sites := 0
  let mut counts := #[0,0,0,0]
  let mut bad := 0
  let mut first := ""
  let directed := ["[&x x,*x]", "{&x x: *x}", "[? &x x : *x]", "[? :]", "{? :}", "[? [a]: b]", "{? [a]: b}", "[ : ]", "{ : }", "[&x !t ,y]", "{&x !t : y}", "[a: &x]", "{a: &x}", "[{a: b}: [c]]", "{[a]: {b: c}}"]
  let all := (List.range 6).flatMap fun n => (fragments n).flatMap fun w => ["["++w++"]","{"++w++"}"]
  for input in all ++ directed do
    if let .ok ts := scanFiltered input then
      scans := scans+1
      let mut stack : Option (List Bool) := some []
      for i in List.range ts.size do
        if let some bs := stack then
          if let some b := bs.getLast? then
            if i > 0 && (ts[i-1]!.val == .flowEntry || ts[i-1]!.val == (if b then .flowSequenceStart else .flowMappingStart)) then
              sites := sites+1
              let p := ({tokens:=ts,pos:=i} : ParseState).declareAnchor "x"
              for fuel in List.range 9 ++ [4*ts.size+8] do
                if let some (which,q) := entry p b fuel then
                  counts := counts.modify which (·+1)
                  if !boundary q then
                    bad := bad+1
                    if first == "" then first := s!"{repr input} at {i}, fuel={fuel}, which={which}, endpoint={q.pos}, {repr q.peek?}"
                    if bad ≤ 4 then IO.println s!"REFUTER {first}"
        stack := checkedStep stack ts[i]!.val
  IO.println s!"inputs={all.length+directed.length} successfulScans={scans} actualEntrySites={sites} returnsByClass={repr counts} boundaryRefuters={bad} first={repr first}"
  if bad > 0 then throw (IO.userError "entry premise refuted")
