import Tests.TraceEnum
open L4YAML L4YAML.Scanner Tests.TraceEnum
namespace OwnerSearch

structure Row where
  input : String
  step : Nat
  suffix : List Char
  line : Nat
  col : Nat
  depth : Nat
  owner : Int
  width : Nat
  cut : Option Nat

def observe (pre rest : String) : Option Row := do
  let i := pre ++ rest
  let mut s := (ScannerState.mk' i).emit .streamStart
  for k in [:pre.length+1] do
    let .ok (some t) := scanNextToken s | none
    let .ok (some (p,c)) := scanNextToken_preprocess s | none
    if p.offset==pre.length && c=='x' then
      if !(scan i).isOk then return ← none
      let es := traces i
      if es.isEmpty || !(es.all wf) then return ← none
      let rc := match scan (i.dropEnd 1).toString with
        | .ok _ => none
        | .error e => some e.ctorIdx
      return ⟨i,k,i.toList.drop p.offset,p.line,p.col,p.flowLevel,p.currentIndent,t.offset-p.offset,rc⟩
    s := t
  none

def candidate (a b : Row) : Bool :=
  a.suffix==b.suffix && a.line==b.line && a.col==b.col && a.depth==b.depth &&
  a.width != b.width && a.cut.isNone && b.cut==some 33

def search : List (Row × Row) := Id.run do
  let mut pairs := []
  for lb in ["\n","\r","\r\n","\n\n"] do
    for indent in [""," ","  ","   "] do
      for node in ["[]","{}","- []","- {}","a: []",": []","? []","- [x]","- [[]]","- [a, b]"] do
        let rest := "x" ++ lb ++ indent ++ node
        let rows := [""," ","  ","   ","    ","- ","? ",": ","a: ","- - ","- a: "," - ","--- ","!t ","&a "].filterMap fun pre => observe pre rest
        for a in rows do
          for b in rows do
            if candidate a b then pairs := (a,b)::pairs
  return pairs.reverse

end OwnerSearch
open OwnerSearch
def main : IO Unit := do
  let rows := search
  let some (a,b) := (rows.mergeSort fun x y => x.1.input.length ≤ y.1.input.length).head?
    | throw (IO.userError "no distinguishing pair")
  IO.println s!"pairs={rows.length} root={repr a.input} seq={repr b.input} steps={a.step},{b.step} widths={a.width},{b.width} owner={a.owner},{b.owner}"
  if rows.any (fun p => p.1.owner==p.2.owner) then throw (IO.userError "equal-owner collision")
