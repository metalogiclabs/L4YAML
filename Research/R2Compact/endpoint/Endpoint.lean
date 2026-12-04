import L4YAML.Proofs.Foundation.SurfaceSpan

open L4YAML L4YAML.Surface L4YAML.Proofs.SurfaceSpan
namespace R2Endpoint

private def firstNonSpace : List Char → Option Char
  | [] => none
  | c :: cs => if c = ' ' then firstNonSpace cs else some c

private theorem indentKeepsFirst {k : Nat} {a q : SurfPos} (ind : SIndent k a q) :
    firstNonSpace a.chars = firstNonSpace q.chars := by
  induction ind with
  | zero => rfl
  | succ _ _ _ _ _ ih => simpa [firstNonSpace] using ih

private theorem literalFirst {c : Char} {a b : SurfPos} (h : GLit c a b) (ne : c ≠ ' ') :
    firstNonSpace a.chars = some c := by
  cases h
  simp [firstNonSpace, ne]

theorem sequenceEndsAtQuestionLanding {k n : Nat} {a q post z : SurfPos}
    (ind : SIndent k a q) (tok : GLit '?' q post) (seq : SCompactSeqTail n a z) : z = a := by
  have qhead := (indentKeepsFirst ind).trans (literalFirst tok (by decide))
  cases seq with
  | nil => rfl
  | cons _ _ _ _ _ _ hi hd _ _ _ =>
    have dashHead := (indentKeepsFirst hi).trans (literalFirst hd (by decide))
    have impossible : (some '?' : Option Char) = some '-' := qhead.symm.trans dashHead
    exact False.elim ((by decide : (some '?' : Option Char) ≠ some '-') impossible)

theorem questionConsumes {k : Nat} {a q post v e : SurfPos}
    (ind : SIndent k a q) (tok : GLit '?' q post)
    (node : SBlockIndented k .blockOut post v) (tail : SCompactMapTail k v e) :
    e.chars.length < a.chars.length := by
  have hi := (sIndent_suffix ind).length_le
  have hn := (sBlockIndented_suffix node).length_le
  have ht := (sCompactMapTail_suffix tail).length_le
  have hq : post.chars.length < q.chars.length := by cases tok; simp
  omega

theorem noSequenceAtRequestedEndpoint {n k : Nat} {a q post v e : SurfPos}
    (ind : SIndent k a q) (tok : GLit '?' q post)
    (node : SBlockIndented k .blockOut post v) (tail : SCompactMapTail k v e) :
    ¬ SCompactSeqTail n a e := by
  intro seq
  have smaller := questionConsumes ind tok node tail
  have same := sequenceEndsAtQuestionLanding ind tok seq
  simpa [same] using smaller

end R2Endpoint
