import Lean.Data.Json
import ReturnOracle
import Tests.TraceEnum
open Tests.ReturnOracle L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf

def slots (events : List Event) := events.filterMap fun
  | .defineAnchor a => if a.startsWith "@" then some (a.splitOn "/") else none
  | _ => none

def tailAt (i : String) (n : Nat) := (String.Pos.Raw.extract i ⟨n⟩ i.rawEndPos).toList
def captureSpans (i : String) : List (String × Nat × Nat × Nat × Bool × Bool) := Id.run do
  let mut s := (ScannerState.mk' i).emit .streamStart
  if s.peek? == some '\uFEFF' then s := s.consumeBOM
  let mut vals := []
  for _ in [:i.utf8ByteSize+1] do
    let .ok (some t) := scanNextToken s | break
    let .ok (some (p,c)) := scanNextToken_preprocess s | break
    if s.flowLevel == 0 && (scanNextToken t).isOk then
      let kind := match t.tokens.back? with
        | some ⟨_, .scalar _ .plain, _⟩ => "@plain"
        | some ⟨_, .scalar _ _, _⟩ => if c == '|' || c == '>' then "@block" else ""
        | _ => ""
      if kind != "" && t.tokens.size > s.tokens.size then
        let endp := skipSep ⟨tailAt i t.offset,t.col⟩
        vals := (kind,(p.currentIndent + 1).toNat,(tailAt i p.offset).length,endp.chars.length,decide (t.line>p.line),
          endp.chars.isEmpty || endp.col < (p.currentIndent+1).toNat || (endp.col==0 && docBoundaryAt endp.chars)) :: vals
    s := t
  return vals

def generated : Array (String × String) := Id.run do
  let mut rows := #[]
  for pre in ["","--- ","- ","a: ","- a: ","? ","? a\n: ","- - ","&a ","- &a ","a:\n - ","a: x\nb: ","---\n  ","x\n...\n--- ","-\n  ? ","a: &a\n  ","a:\n - &b ","!!str "] do
    for x in ["x","x: y","x:","-","?","x:y","x #c","x\t","x\n\n","!t x","&a x","|","|1","|2-",">","'x'","[x]","\"x\"","x\n  z","x\r"] do
      for w in ["\n","\n ","\n  ","\n   ","\n    ","\n     ","\n\t","\r\n ","\n # x\n  ","\n\n\t ","\n  \t","\n# t\n"] do
        for y in ["[","{","[x]","x","a: [x]","- [x]","x\n  [","[\n]",": x","---\n[","...\n--- []","--- []","...","-","?","? k\n: []","!a","*a","|","x:","[ ]\n-","{}","a\n[",":","x#","x : y","\t#c"] do
          let i := pre++x++w++y
          rows := rows.push ("generated",i)
  return rows

def main (args : List String) : IO Unit := do
  let mut checked := 0
  let mut ct := 0
  let mut unequal := 0
  let mut noJoint := 0
  let mut nonKey := 0
  let mut mismatch := 0
  let mut report := #[]
  let mut bad := 0
  let mut casesN := 0
  let mut seen := #[]
  let rows ← match args with
    | [] => pure generated
    | [path] => do
      let .ok j := Lean.Json.parse (← IO.FS.readFile path) | throw (IO.userError "bad json")
      let .ok rows := Lean.fromJson? (α:=Array (String × String)) j | throw (IO.userError "bad rows")
      pure rows
    | _ => throw (IO.userError "expected zero or one suite path")
  for (name,i) in rows do
    if !args.isEmpty then
      let original := Tests.TraceEnum.traces i
      let projected := (traces i).map fun ev => ev.filter fun e => (slots [e]).isEmpty
      unless original.all projected.contains && projected.all original.contains do
        throw (IO.userError s!"instrumentation changed trace set {name}")
    let vals := captureSpans i
    casesN := casesN+1
    if vals.isEmpty && (scan i).isOk then continue
    let es := traces i
    if es.isEmpty || !(es.all fun ev => wf (ev.filter fun e => (slots [e]).isEmpty)) then continue
    checked := checked+1
    if let .error er := scan i then
      bad := bad+1
      if !seen.contains er.ctorIdx then
        seen := seen.push er.ctorIdx
        IO.println s!"error {er.ctorIdx} {repr i}"
    let all := es.flatMap slots
    if !(es.any fun events => vals.all fun (k,n,b,e,_,exitOk) =>
        (slots events).any fun z => z[2]? == some (toString b) && z[3]? == some (toString e) &&
          ((z[0]? == some k && z[1]? == some (toString n) && (k=="@block" || exitOk)) ||
           (k=="@plain" && z[0]? == some "@key" && (i.toList.drop (i.length-e)).head? == some ':'))) then
      noJoint := noJoint+1
      if noJoint ≤ 10 then IO.println s!"noSource {name} {repr i} {repr vals} {repr all}"
    for (k,n,b,e,multi,_) in vals do
      ct := ct+1
      let matches' := all.filter fun z => z[2]? == some (toString b) && z[3]? == some (toString e) &&
        (z[0]? == some k || (k=="@plain" && z[0]? == some "@key"))
      let eq := matches'.any fun z => z[1]? == some (toString n)
      if matches'.isEmpty then
        mismatch := mismatch+1
        if mismatch ≤ 10 then IO.println s!"miss {repr i} {repr (k,n,b,e,multi)} {repr all}"
      else if !eq then
        if matches'.any (fun z => z[0]? != some "@key") then nonKey := nonKey+1
        unequal := unequal+1
        let label := s!"{k}/{multi}/{(matches'.head?.getD [])[0]?}"
        if !report.contains label then
          report := report.push label
          IO.println s!"floor {repr i} {repr (k,n,b,e,multi)} {repr matches'}"
  IO.println s!"N={casesN} bad={bad} checked={checked} scalarSteps={ct} differentFloor={unequal} mismatches={mismatch} noJoint={noJoint} nonKey={nonKey}"
