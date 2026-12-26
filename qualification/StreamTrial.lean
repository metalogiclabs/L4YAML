import Tests.TraceEnum
open L4YAML L4YAML.Scanner Tests.TraceEnum

/- Bounded discovery. TraceEnum is a search instrument, never a payer. -/
namespace StreamTrial

def residual : List Nat := [0,19,20,22,25,26,30,36,41,42]

def retain (s : String) (k : Nat) (prev : List (Nat × String)) :=
  if prev.any (fun (j,w) => j == k && w.utf8ByteSize ≤ s.utf8ByteSize) then prev
  else (k,s) :: prev.filter (fun (j,_) => j != k)

/-- Native residuals, including the terminal state before an end guard. -/
structure Cut where
  input : String
  suffix : String
  col : Nat
  depth : Nat
  indent : Int
  line : Nat
  allowed : Bool
  deriving Repr

def cuts (i : String) : List Cut := Id.run do
  let mut s := (ScannerState.mk' i).emit .streamStart
  if s.peek? == some '\uFEFF' then s := s.consumeBOM
  let mut acc := []
  for _ in [:i.utf8ByteSize+1] do
    let tail := String.Pos.Raw.extract i ⟨s.offset⟩ i.rawEndPos
    acc := (⟨i,tail,s.col,s.flowLevel,s.currentIndent,s.line,s.simpleKeyAllowed⟩ : Cut) :: acc
    let .ok (some t) := scanNextToken s | break
    s := t
  return acc

def projection (v : Cut) (n : Nat) :=
  (v.suffix, if n ≥ 1 then v.depth else 0, if n ≥ 2 then v.col else 0,
    if n ≥ 3 then v.indent else 0, if n ≥ 4 then v.line else 0, n ≥ 5 && v.allowed)

def pairs (good : List Cut) (bad : List (Nat × Cut)) : IO Unit := do
  let mut found : List Nat := []
  for n in [5,4,3,2,1,0] do
    let mut index := Std.HashMap.emptyWithCapacity
    for v in good do
      let key := projection v n
      if let some (old : Cut) := index[key]? then
        if old.input.length ≤ v.input.length then continue
      index := index.insert key v
    let mut best : Std.HashMap Nat (Cut × Cut) := {}
    for (k,v) in bad do
      if found.contains k then continue
      let some u := index[projection v n]? | continue
      if let some (a,b) := best[k]? then
        if a.input.length+b.input.length ≤ u.input.length+v.input.length then continue
      best := best.insert k (u,v)
    for k in residual do
      if let some (u,v) := best[k]? then
        found := k::found
        IO.println s!"k={k} level={n} suffix={repr u.suffix} pass={repr u.input} refuse={repr v.input}"
        let a := u.input.utf8ByteSize - u.suffix.utf8ByteSize
        let b := v.input.utf8ByteSize - v.suffix.utf8ByteSize
        IO.println s!"theorem lost{k} : Loses {k} {n} := by refine ⟨{repr u.input}, {repr v.input}, {a}, {b}, ?_⟩; decide +kernel"
  IO.println s!"suffix collisions={found.length}/{residual.length}"

def trial : IO Unit := do
  let mut seen : Std.HashSet String := {}
  let mut reached := 0
  let mut refused := 0
  let mut grammatical := 0
  let mut missed := 0
  let mut negative := []
  let mut good := []
  let mut bad := []
  let mut both := []
  for p in ["","--- ","a: ","? ","- ","? x\n: ","?\n  ","a:\n  ","x: y\n","? ? ","&a ","- ? ","? &a\n  ","? k:\n  ","x:\n- ","---\n  ","?\n- ","? x\n: ? "] do
    for node in ["","a","a: b",":",": b","?","? k","? k: v","- x","-","&a","!t","!t &a","&a &b","&a *a","*a","[a]","[&a x, *a]","[a,","{a:","'a","\"a","|","-\tx","[]:"] do
      for gap in [" ", "\t","\n","\n ","\n  ","\n   ","\n    ","\r\n  ","\n\t","\n #x\n  "] do
        for tail in [":",": y",": k: v",": - x","? k","- z","-","!t x","&a x","*a","[]","a","x: y",": []","b'","b\"","x]","x}","...","---"] do
          let i := p ++ node ++ gap ++ tail
          if seen.contains i then continue
          seen := seen.insert i
          let .error e := scan i | continue
          if !residual.contains e.ctorIdx then continue
          refused := refused+1
          if let some v := (cuts i).head? then bad := (e.ctorIdx,v) :: bad
          negative := retain i e.ctorIdx negative
          let es := traces i
          if es.isEmpty then continue
          grammatical := grammatical+1
          if !es.all wf then continue
          missed := missed+1
          both := retain i e.ctorIdx both
          if missed ≤ 10 then IO.println s!"candidate {e.ctorIdx} {repr i}"
  for i in seen do
    if i.length > 10 then continue
    let .ok _ := scan i | continue
    let es := traces i
    if es.isEmpty || !es.all wf then continue
    reached := reached+1
    good := cuts i ++ good
  IO.println s!"unique={seen.size} residualRefusals={refused} grammatical={grammatical} wellFormedRefusals={missed} shortPositiveControls={reached}"
  IO.println s!"refusal controls={repr (negative.mergeSort fun a b => a.1 ≤ b.1)}"
  IO.println s!"candidates={repr both}"
  pairs good bad
  if missed > 0 || reached == 0 || negative.length != residual.length then
    throw (IO.userError "investigate the candidate or missing controls")
end StreamTrial

def main : IO Unit := StreamTrial.trial
