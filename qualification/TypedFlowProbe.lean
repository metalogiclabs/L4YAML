import TypedFlowClosure
open L4YAML L4YAML.Scanner

open L4YAML.Tests.Guards.TypedFlowClosure
open L4YAML.Proofs.DirectiveRuns (toks)

def replay (ts : Array (Positioned YamlToken)) : Option (List Bool) :=
  checked (toks ts)

def seed (input : String) : ScannerState :=
  let s := (ScannerState.mk' input).emit .streamStart
  match s.peek? with | some '\uFEFF' => s.consumeBOM | _ => s

def walk (s : ScannerState) (fuel : Nat) : Nat × Nat × Nat :=
  let bad := if replay s.tokens == some s.flowStack.toList then 0 else 1
  let nested := if s.flowStack.size > 1 then 1 else 0
  match fuel with
  | 0 => (1,bad,nested)
  | k+1 =>
    match scanNextToken s with
    | .ok (some q) =>
      let (n,b,d) := walk q k
      (n+1,b+bad,d+nested)
    | _ => (1,bad,nested)

def candidates : List String :=
  let a := ["x","a: x","? x",": x","&a","!t","*a","&a x","!t [x]","[x]","{a: x}","[","{","]","}",",","?","a:","---","...","# c","\n","", "a\n  b", "'x'", "\"a\""]
  (a.flatMap fun x => a.flatMap fun y => a.flatMap fun z =>
    ["["++x++", "++y++", "++z++"]", "{"++x++", "++y++", "++z++"}",
     x++"\n"++y++"\n"++z, "[{"++x++": ["++y++", "++z++"]}]",
     "a: ["++x++", {"++y++": "++z++"}]"]) ++
  ["\uFEFF[{}]","[{}]","[{]}","[a}","{a]","[","{","\uFEFF",""]

def main : IO Unit := do
  let mut states := 0
  let mut failed := 0
  let mut nested := 0
  let mut accepted := 0
  let mut finalBad := 0
  for s in candidates do
    let (n,b,d) := walk (seed s) (4*(s.utf8ByteSize+1))
    states := states+n
    failed := failed+b
    nested := nested+d
    if b > 0 && failed ≤ 20 then IO.println s!"PREFIX {repr s}"
    match scanFiltered s with
    | .ok ts =>
      accepted := accepted+1
      if replay ts != some [] then
        finalBad := finalBad+1
        if finalBad ≤ 20 then IO.println s!"FINAL {repr s}"
    | .error _ => pure ()
  let neg := [[YamlToken.flowSequenceStart, .flowMappingEnd], [.flowMappingStart,.flowSequenceEnd],[.flowSequenceEnd], [.flowMappingEnd]]
  let negBad := neg.filter (fun xs => xs.foldl checkedStep (some []) != none) |>.length
  IO.println s!"inputs={candidates.length} states={states} nested={nested} accepted={accepted} prefixBad={failed} finalBad={finalBad} negativeBad={negBad}"
  if failed+finalBad+negBad != 0 then throw (IO.userError "refuted")
