import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace UnderRunRoleControl
def prefixes : List String := ["k:\n", "k:\r\n", "k:\n #comment\n", "a: b\nk:\n", "outer:\n  k:\n  ", "? k:\n", "? ? k:\n", "? &x k:\n", "-\n", "-\n ", "? -\n", "? -\n ", "? - a\n", "? - a\n ", "? &x - a\n", "? &x g\n", "?\n  -\n", "?\n  - a\n", "?\n  - a\n ", "? &x g\n  - a\n", "?\n  ? - a\n"]
def bodies : List String := ["[]", "{}", "[a]", "{a: b}", "[a,\n b]", "{a:\n b}", "[&x a,*x]", "[!t a]", "[[a],{b: [c,d]}]", "[é,λ]"] ++
  ([1020,1021,1022,1023,1024,1025,2048].map fun size => "[" ++ String.ofList (List.replicate size 'a') ++ "]") ++
  ([510,511,512,513,1024].map fun size => "[" ++ String.ofList (List.replicate size 'é') ++ "]")
def suffixes : List String := ["", ": c", "\n: c", " #comment\n: c", "\n---\nx", "\n...\n", "\n? x\n: c"]
def firstClose : Nat → ScannerState → Option ScannerState
  | 0, _ => none
  | n+1, before => match scanNextToken before with
    | .ok (some after) => if before.flowLevel > 0 && after.flowLevel == 0 then some after else firstClose n after
    | _ => none
-- This is a physical under-floor filter, not a constructed OpenUnderRun.
def rows : Nat → ScannerState → List (Bool × Bool)
  | 0, _ => []
  | n+1, before => match scanNextToken before with
    | .ok (some after) =>
      let found := if before.flowLevel == 0 && after.flowLevel > 0 then
        match scanNextToken_preprocess before with
        | .ok (some (opening,_)) =>
          if opening.col < L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf before then
            match firstClose n after with
            | none => [(false,false)]
            | some closed => match scanNextToken_preprocess closed with
              | .ok (some (prep,':')) => [(
                  (scanValueClearKey prep).simpleKey.possible &&
                  prep.simpleKey.pos.offset < prep.offset && prep.simpleKey == opening.simpleKey,
                  ((underIndentedFlowValuePos? closed).isSome || (danglingNodePos? closed).isSome) &&
                    !prep.simpleKeyAllowed)]
              | _ => [(false,false)]
          else []
        | _ => [(false,false)]
        else []
      found ++ rows n after
    | _ => []
end UnderRunRoleControl
def main : IO Unit := do
  let mut inputs := 0
  let mut accepted := 0
  let mut underfloor := 0
  let mut exceptions := 0
  let mut guardExceptions := 0
  for leading in UnderRunRoleControl.prefixes do
    for body in UnderRunRoleControl.bodies do
      for suffix in UnderRunRoleControl.suffixes do
        let input := leading ++ body ++ suffix
        inputs := inputs+1
        if (scan input).isOk then
          accepted := accepted+1
          let observed := UnderRunRoleControl.rows ((input.utf8ByteSize+1)*4) (scanSeed input)
          underfloor := underfloor+observed.length
          if !observed.all Prod.fst then
            exceptions := exceptions+1
            IO.println s!"Accepted physical-underfloor original-key inference REFUTED: {repr input}"
          if !observed.all Prod.snd then
            guardExceptions := guardExceptions+1
            IO.println s!"Accepted physical-underfloor original-key guard certificate REFUTED: {repr input}"
  IO.println s!"Under-run role control: inputs={inputs}; accepted={accepted}; qualifying openings={underfloor}; role exceptions={exceptions}; guard exceptions={guardExceptions}"
  -- Preserve negative readings as data; this prices a candidate, not a gate.
