import Lean
import R2Retained

open Lean

/- Private pre-proof refuter for the width/column part of Steps.switchQuestion.
   Grammar substitution is checked by the kernel proof, not by this model.
   The original columns can be arbitrary; no ordering is assumed for them. -/
inductive Op where
  | dash (m : Nat)
  | question (m : Nat)
  | explicitValue (m : Nat)
  | landedQuestion (extra : Nat)
  | landedValue (extra : Nat)
  | landedEntry (extra : Nat)
  | landed (extra : Nat)
  | sibling
  deriving Repr

structure Point where
  width : Nat
  cols : List Nat
  deriving Repr

def ops : List Op := [.dash 0, .dash 2, .question 0, .question 2,
  .explicitValue 0, .landedQuestion 0, .landedQuestion 2,
  .landedValue 0, .landedEntry 0, .landed 0, .landed 2, .sibling]

def applyOp (p : Point) : Op → Point
  | .question m => ⟨p.width+1+m, (p.width+1+m)::p.cols⟩
  | .landedQuestion m => ⟨p.width+1+m, (p.width+1+m)::p.cols⟩
  | .dash m | .explicitValue m | .landedValue m | .landedEntry m =>
    ⟨p.width+1+m, p.cols⟩
  | .landed m => ⟨p.width+m, p.cols⟩
  | .sibling => p

def paths : Nat → List (List Op)
  | 0 => [[]]
  | n+1 => [] :: (ops.flatMap fun op => (paths n).map (op :: ·))

def main : IO Unit := do
  let mut held := 0
  let mut failedHypothesis := 0
  let mut refuted := 0
  let mut belowChecks := 0
  let mut initialSelectionRejected := 0
  let mut rootRewinds := 0
  for width in [0,1,2,5] do
    for initial in ([[], [0], [width], [3,0], [8,3,0]] : List (List Nat)).eraseDups do
      let first : Point := ⟨width,initial⟩
      for path in paths 3 do
        let last := path.foldl applyOp first
        for col in last.cols do
          if initial.contains col then
            failedHypothesis := failedHypothesis + 1
            initialSelectionRejected := initialSelectionRejected + 1
          else
            let mut cursor := first
            let mut focused : Option Point := none
            for op in path do
              let next := applyOp cursor op
              if next.cols != cursor.cols && next.width == col then
                focused := some cursor
              cursor := next
            match focused with
            | none => refuted := refuted + 1
            | some before =>
              let covered := last.cols.all fun x => x >= col || before.cols.contains x
              if covered then held := held + 1 else refuted := refuted + 1
        for col in last.cols do
          belowChecks := belowChecks + 1
          if !(initial.contains col) && !(width < col) then refuted := refuted + 1
        if initial == [width] then
          -- DocumentOpening's question cases have exactly this singleton.
          -- Rewind to its original key slot after a landing at that width.
          for col in last.cols.filter (· <= width) do
            rootRewinds := rootRewinds + 1
            if !(initial.contains col) then refuted := refuted + 1
  if held == 0 || belowChecks == 0 || initialSelectionRejected == 0 then
    throw (IO.userError "vacuous campaign")
  IO.println (Json.mkObj [("theorem-holds",toJson held),
    ("failed-hypothesis",toJson failedHypothesis), ("theorem-refuted",toJson refuted),
    ("below-column-checks",toJson belowChecks),
    ("inherited-column-selections-excluded",toJson initialSelectionRejected),
    ("root-question-rewinds",toJson rootRewinds),
    ("scope",toJson "width/column projection only; all eight Steps constructors, fuel 0..3")]).compress
  if refuted != 0 then throw (IO.userError "theorem-refuted")
