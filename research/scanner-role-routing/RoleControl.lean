import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
def roleInputs : List (String × Bool) := [
 ("a: [b]\n: c",true), ("a: {b: c}\n: d",true),
 ("a: [b]\n: [c]\n: d",true), ("a: [b]\n: &x [c]\n: *x",true),
 ("a: [b]\n: \n- c\n- d",true), ("a: [b]\n: \n  ? c\n  : d",true),
 ("[a]\n: b",false), ("a: [b]\n  : c",false),
 (": a: b",false), ("? key\n: a: b",true),
 ("k:\n[a]: b\n",true), ("? [a,\n b]\n: c",true),
 ("? \n  a: [b]\n  :\n  - c\n: z",true),
 ("a:\n  b: [c]\n  : d",true), ("a: [b]\n\t: c",false)]
def unwindCases : List (Array IndentEntry) := [#[],#[⟨-1,false⟩],
 #[⟨-1,false⟩,⟨0,false⟩,⟨2,true⟩],#[⟨4,false⟩,⟨0,true⟩,⟨3,false⟩]]
def unwindSafe (rows : Array IndentEntry) (column : Int) (fuel : Nat) : Bool :=
  let sc := {ScannerState.mk' "" with indents := rows}
  (List.range rows.size).all fun i =>
    match rows[i]? with
    | none => true
    | some entry => !(entry.column ≤ column) ||
        (unwindIndentsLoop sc column fuel).indents[i]? == some entry
def main : IO Unit := do
 let mut pass := 0
 for (input,expected) in roleInputs do
   let actual := match scan input with | .ok _ => true | .error _ => false
   IO.println s!"{repr input}: scanner={actual}; expected={expected}"
   unless actual == expected do throw (IO.userError "role control refuted")
   pass := pass+1
 IO.println s!"Role controls PASS: {pass}/{roleInputs.length}"
 let mut cases : Nat := 0
 for rows in unwindCases do
   for column in ([-1,0,1,2,4] : List Int) do
     for fuel in [0,1,2,rows.size+1] do
       unless unwindSafe rows column fuel do throw (IO.userError "surviving row refuted")
       cases := cases+1
 IO.println s!"Unwind row controls PASS: {cases}; empty/singleton/nested/unordered; fuels0/1/2/size+1"
