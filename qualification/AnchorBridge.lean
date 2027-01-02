import qualification.AnchorObservation
open L4YAML L4YAML.Scanner L4YAML.Scanner.Indexed
open L4YAML.Scanner.Indexed.ScannerStateIx
namespace CursorBridge.AnchorObservation
open L4YAML.Indexed
lemma sameAnchorName {i : String} {s : ScannerState} {x : IxCursor i} (h : Same s x) (hx : Legal x) (acc : String) (fuel : Nat) :
    Collected (collectAnchorNameLoop s acc fuel) (collectAnchorNameLoopIx x acc fuel) := by
  induction fuel generalizing s x acc with
  | zero => exact ⟨rfl,h,hx⟩
  | succ fuel ih =>
    have ha := legal_step hx
    rw [collectAnchorNameLoop,collectAnchorNameLoopIx,(observations h).2.1]
    cases hp : x.peek? with
    | none => exact ⟨rfl,h,hx⟩
    | some ch =>
      dsimp only
      split
      · exact ih (advance h ha.1) ha.2 _
      · exact ⟨rfl,h,hx⟩

lemma testedName {i : String} {s : ScannerState} {v : ScannerStateIx i}
    (pair : Nested s v) (h : SameNames s.definedAnchors v.definedAnchors) :
    s.definedAnchors.any (· == (collectAnchorNameLoop s.advance "" (s.inputEnd - s.advance.offset)).1) =
    v.definedAnchors.any (· == (collectAnchorNameLoopIx v.advance.cursor "" (i.utf8ByteSize - v.advance.cursor.pos.offset)).1) := by
  have old := pair.live.ready.1.pair
  have next := move old
  have eq := (sameAnchorName next.pos next.legal "" (i.utf8ByteSize - v.advance.cursor.pos.offset)).1
  rw [old.pos.bound,next.pos.off,eq]
  exact h _

lemma indexedGate {i : String} (v : ScannerStateIx i)
    (nonempty : (collectAnchorNameLoopIx v.advance.cursor "" (i.utf8ByteSize - v.advance.cursor.pos.offset)).1.isEmpty = false) :
    (scanAnchorOrAliasIx v false).isOk =
      look v.definedAnchors (collectAnchorNameLoopIx v.advance.cursor "" (i.utf8ByteSize - v.advance.cursor.pos.offset)).1 := by
  unfold scanAnchorOrAliasIx look
  cases a : v.definedAnchors.any (· == (collectAnchorNameLoopIx v.advance.cursor "" (i.utf8ByteSize - v.advance.cursor.pos.offset)).1) <;>
    simp only [a,nonempty,Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_eq_true,ite_true,ite_false] <;> rfl

#print axioms sameAnchorName
#print axioms testedName
#print axioms indexedGate

end CursorBridge.AnchorObservation
