import qualification.AnchorBridge
import qualification.WhiteBridge
open L4YAML L4YAML.Scanner L4YAML.Indexed
open L4YAML.Scanner.Indexed L4YAML.Scanner.Indexed.ScannerStateIx
namespace CursorBridge.AnchorObservation
variable {i : String} {s : ScannerState} {y : ScannerStateIx i}

structure MatchState (s : ScannerState) (y : ScannerStateIx i) : Prop where
  frame : Frame s y
  names : SameNames s.definedAnchors y.definedAnchors

lemma MatchState.advance (h : MatchState s y) : MatchState s.advance y.advance := by
  refine ⟨h.frame.move,?_⟩
  unfold ScannerState.advance
  dsimp only
  repeat' split
  all_goals exact h.names

lemma collect {x : IxCursor i} (h : MatchState s {y with cursor := x})
    (a : String) (n : Nat) :
    (collectAnchorNameLoop s a n).1 = (collectAnchorNameLoopIx x a n).1 ∧
    MatchState (collectAnchorNameLoop s a n).2
      {y with cursor := (collectAnchorNameLoopIx x a n).2} := by
  induction n generalizing s x a with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    have pos : Same s x := h.frame.nest.live.ready.1.pair.pos
    rw [collectAnchorNameLoop,collectAnchorNameLoopIx,(observations pos).2.1]
    cases hp : x.peek? with
    | none => exact ⟨rfl,h⟩
    | some ch =>
      dsimp only
      split
      · exact ih (x := x.advance) h.advance _
      · exact ⟨rfl,h⟩

lemma emitName (h : MatchState s y) (p : YamlPos) (a : String) (b : Bool)
    (ho : p.offset ≤ y.cursor.pos.offset) :
    let tok := if b then YamlToken.anchor a else YamlToken.alias a
    let l := s.emitAt p tok
    let r := y.emitAt p tok ho
    MatchState {l with simpleKeyAllowed := false, definedAnchors := if b then l.definedAnchors.push a else l.definedAnchors}
      {r with simpleKeyAllowed := false, definedAnchors := if b then r.definedAnchors.push a else r.definedAnchors} := by
  intro tok l r
  have k := h.frame.nest
  have v := k.live
  have u := v.ready.1
  have w := CursorBridge.emitAt u.pair p tok ho
  refine ⟨⟨⟨⟨⟨⟨⟨⟨w.pos.src,w.pos.bound,w.pos.off,w.pos.line,w.pos.col⟩,w.legal,w.tokens⟩,
    u.columns,u.flow,u.dirs⟩,rfl⟩,v.pending,v.line,v.col,v.stack,v.poss,v.saved⟩,
    k.keys,k.explicit⟩,h.frame.check⟩,?_⟩
  cases b
  · exact h.names
  · exact update h.names a

-- The legacy dispatcher tests presence before the alias collector, then
-- records declarations after successful recognition. Keep post-alias trailing
-- validation separate, since it can reject a successfully collected name.
def legacyName (s : ScannerState) (b : Bool) : Except ScanError ScannerState :=
  let a := (collectAnchorNameLoop s.advance "" (s.inputEnd - s.advance.offset)).1
  if !b && !(s.definedAnchors.any (· == a)) then
    .error (.undefinedAlias a s.currentPos.line s.currentPos.col)
  else
    (scanAnchorOrAlias s b).map fun t =>
      { t with definedAnchors := if b then t.definedAnchors.push a else t.definedAnchors }

set_option maxHeartbeats 1600000 in
lemma nameStep (h : MatchState s y) (b : Bool) :
    Outcome MatchState (legacyName s b) (scanAnchorOrAliasIx y b) := by
  have pos := h.frame.nest.live.ready.1.pair.pos
  have off := h.advance.frame.nest.live.ready.1.pair.pos.off
  have pair := collect (y := y.advance) (x := y.advance.cursor) h.advance ""
    (i.utf8ByteSize - y.advance.cursor.pos.offset)
  have eq := pair.1
  have post := pair.2
  have test := h.names (collectAnchorNameLoopIx y.advance.cursor ""
    (i.utf8ByteSize - y.advance.cursor.pos.offset)).1
  unfold look at test
  unfold legacyName scanAnchorOrAlias scanAnchorOrAliasIx
  simp only [pos.bound,off,eq,test,(observations pos).1]
  split
  · rfl
  · by_cases he : (collectAnchorNameLoopIx y.advance.cursor ""
        (i.utf8ByteSize - y.advance.cursor.pos.offset)).1.isEmpty = true
    · simp only [if_pos he]
      rfl
    · simp only [if_neg he]
      exact emitName post y.cursor.pos (collectAnchorNameLoopIx y.advance.cursor ""
        (i.utf8ByteSize - y.advance.cursor.pos.offset)).1 b
        (Nat.le_trans (IxCursor.advance_offset_monotonic y.cursor)
          (collectAnchorNameLoopIx_offset_monotonic y.advance.cursor ""
            (i.utf8ByteSize - y.advance.cursor.pos.offset)))
#print axioms MatchState.advance
#print axioms collect
#print axioms emitName
#print axioms nameStep
end CursorBridge.AnchorObservation
