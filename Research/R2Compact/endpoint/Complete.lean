import BarePrefix
open L4YAML L4YAML.Surface R2Domain
namespace R2Bare
set_option maxHeartbeats 400000

theorem beforeComments {r c q n} (wide : 2 ≤ n)
    (props : GOpt (GSeq (SSeparate (n+1) .blockIn) (SCNsProperties (n+1) .blockIn)) (slot r c) q) :
    q = slot r c := by
  cases props
  · rfl
  · cases ‹GSeq _ _ _ _›
    exact (noLines (k := n+1) (by omega) ‹SSeparate (n+1) .blockIn (slot r c) _›).elim

theorem landedSequence {r n e} (entries : SBlockSeqEntries n (landing r) e) (wide : 2 < n) : False := by
  cases entries <;> have bound := widthBound ‹SIndent n (landing r) _› <;> omega

theorem landedMapping {r n e} (entries : SBlockMapEntries n (landing r) e) (wide : 2 < n) : False := by
  cases entries <;> have bound := widthBound ‹SIndent n (landing r) _› <;> omega

theorem blockNodeEnds {r c n m} (wide : 2 ≤ n) (node : SBlockNode (n+1) .blockIn (slot r c) m) :
    m = landing r := by
  cases node
  · exact (noLines (k := n+1) (by omega) ‹SSeparate (n+1) .blockIn _ _›).elim
  · exact (noLines (k := n+1) (by omega) ‹SSeparate (n+1) .blockIn _ _›).elim
  · have eq := beforeComments wide ‹GOpt _ _ _›
    subst_vars
    have next := uniqueStart r c _ ‹SSLComments (slot r c) _›
    subst_vars
    exact (landedSequence ‹SBlockSeqEntries _ (landing r) _› (by first | omega | simp only [seqSpaces]; omega)).elim
  · have eq := beforeComments wide ‹GOpt _ _ _›
    subst_vars
    have next := uniqueStart r c _ ‹SSLComments (slot r c) _›
    subst_vars
    exact (landedMapping ‹SBlockMapEntries _ (landing r) _› (by omega)).elim
  · exact (noLines (k := n+1) (by omega) ‹SSeparate (n+1) .flowOut _ _›).elim
  · exact uniqueStart r c _ ‹SSLComments (slot r c) _›

theorem bareItemEnds {r : List Char} {c n : Nat} {m : SurfPos}
    (wide : 2 ≤ n) (h : SBlockIndented n .blockIn (slot r c) m) : m = landing r := by
  cases h
  · cases ‹SIndent _ (slot r c) _›
    cases ‹SCompactSeq _ _ _›
    cases ‹GLit '-' (slot r c) _›
  · cases ‹SIndent _ (slot r c) _›
    cases ‹SCompactMap _ _ _›
    cases ‹SBlockMapEntry _ _ _› <;> first
      | exact (noKey ‹SImplicitKey (slot r c) _›).elim
      | cases ‹GLit '?' (slot r c) _›
      | cases ‹GLit ':' (slot r c) _›
  · exact blockNodeEnds wide ‹SBlockNode (n+1) .blockIn (slot r c) _›
  · exact uniqueStart r c _ ‹SSLComments (slot r c) _›

theorem noBareCompletion {r c n e} (wide : 2 ≤ n) (different : e ≠ landing r) :
    ¬ ∃ m, SBlockIndented n .blockIn (slot r c) m ∧ SCompactSeqTail n m e := by
  rintro ⟨m,item,tail⟩
  rw [bareItemEnds wide item] at tail
  have ind : SIndent 2 (landing r) ⟨'?' :: r,2⟩ := .succ _ _ _ _ (.succ _ _ _ _ (.zero _))
  exact different (R2Endpoint.sequenceEndsAtQuestionLanding ind (.mk _ _) tail)
#print axioms noBareCompletion
end R2Bare
