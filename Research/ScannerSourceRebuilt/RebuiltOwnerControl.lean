import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace Tests.AdversarialInstantiation
/- Capstone 7.7: original ownership -> the three strict R2 consumers ->
   scan_trace_of_gap. Runtime refuters precede the reconstructed proofs.
   They test actual marked-domain transitions, not semantic Owner oracles. -/
namespace RebuiltOwnership
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.RegisterWitness

structure Reading where
  preprocesses : Nat := 0
  colons : Nat := 0
  contents : Nat := 0
  pushes : Nat := 0
  flows : Nat := 0
  bad : Nat := 0
  deriving Repr, Inhabited

def covered (after before : List Nat) : Bool := after.all before.contains

def probe (input : String) (fuel : Nat) : Reading := Id.run do
  let mut sc := scanSeed input
  let mut r : Reading := {}
  for _ in [:fuel] do
    match scanNextToken_preprocess sc with
    | .ok (some (prep,c)) =>
      r := {r with preprocesses := r.preprocesses+1}
      if !covered (markedCols prep) (markedCols sc) then r := {r with bad := r.bad+1}
      let active := if prep.allowDirectives then
        {prep with allowDirectives := false,documentEverStarted := true} else prep
      if c == ':' then
        match scanValue active with
        | .ok after =>
          r := {r with colons := r.colons+1}
          if !covered (markedCols after) (markedCols active) then r := {r with bad := r.bad+1}
        | _ => pure ()
      match scanNextToken_dispatchContent active c with
      | .ok after =>
        r := {r with contents := r.contents+1}
        if !covered (markedCols after) (markedCols active) then r := {r with bad := r.bad+1}
      | _ => pure ()
      if c == '?' && !active.inFlow && isKeyCandidate active then
        match scanNextToken_dispatchBlockIndicators active '?' with
        | .ok (some after) =>
          if after.indents.size == active.indents.size+1 then
            r := {r with pushes := r.pushes+1}
            let oldRows := active.indents.toList.map fun row => (row.column,row.isSequence)
            let newRows := after.indents.toList.map fun row => (row.column,row.isSequence)
            let good := newRows.take oldRows.length == oldRows &&
              after.currentIndent == (active.col : Int) &&
              after.indents.back?.map (·.isSequence) == some false &&
              (markedCols after).contains active.col &&
              covered ((markedCols after).filter (· < active.col)) (markedCols active)
            if !good then r := {r with bad := r.bad+1}
        | _ => pure ()
    | _ => pure ()
    match scanNextToken sc with
    | .ok (some after) =>
      if sc.inFlow then
        r := {r with flows := r.flows+1}
        let beforeRows := sc.indents.toList.map fun row => (row.column,row.isSequence)
        let afterRows := after.indents.toList.map fun row => (row.column,row.isSequence)
        if beforeRows != afterRows || sc.pendingKeys != after.pendingKeys then
          r := {r with bad := r.bad+1}
      sc := after
    | _ => return r
  return r

def inputs : List String :=
  ["", "?", "? [a]\n: b\n", "? ? [a]\n  : b\n: c\n",
   "? ? {a: b}\n  : c\n: d\n", "? &a [x]\n: y\n",
   "-\n  ? [a]\n  : b\n", "k:\n- ? [a]\n  : b\n",
   "? ? [a]: b\n: c\n", "? ? ? [a]\n    : b\n  : c\n: d\n",
   "? ?\n    : w\n    ? h\n    : i\n  : y\n: z\n", "-\n[a]: b\n"]

def total : Reading := Id.run do
  let mut result : Reading := {}
  for input in inputs do
    for fuel in [0,1,2,3,64] do
      let r := probe input fuel
      result := {
        preprocesses := result.preprocesses + r.preprocesses
        colons := result.colons + r.colons
        contents := result.contents + r.contents
        pushes := result.pushes + r.pushes
        flows := result.flows + r.flows
        bad := result.bad + r.bad
      }
  return result

def atState (input : String) : Nat → Option ScannerState
  | 0 => some (scanSeed input)
  | n+1 => (atState input n).bind fun sc => (scanNextToken sc).toOption.join

def ancestorControl : Bool :=
  let input := "? ? [a]\n  : b\n: c\n"
  (scan input).isOk && (L4YAML.TokenParser.parseYaml input).isOk &&
    (atState input 5).map markedCols == some [0,2] &&
    (atState input 7).map markedCols == some [0] &&
    (atState input 8).map markedCols == some []

def applicable : Bool :=
  0 < total.preprocesses && 0 < total.colons && 0 < total.contents &&
    0 < total.pushes && 0 < total.flows

example : total.bad = 0 := by native_decide
example : applicable = true := by native_decide
example : ancestorControl = true := by native_decide
end RebuiltOwnership

end Tests.AdversarialInstantiation
open Tests.AdversarialInstantiation.RebuiltOwnership
def main : IO Unit := do
  IO.println (repr total)
  unless applicable && total.bad == 0 && ancestorControl do
    throw (IO.userError "ownership transition refuter failed")
