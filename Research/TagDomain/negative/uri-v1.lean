import L4YAML.Output.Dump
open L4YAML L4YAML.Dump
namespace TagBoundary

/-- Lexical language of URI bodies, counting a percent escape as one unit. -/
def spelled : List Char → Bool
  | [] => true
  | '%' :: a :: b :: tail => a.isHexDigit && b.isHexDigit && spelled tail
  | c :: tail => (c != '%' && CharPredicates.isUriCharBool c) && spelled tail

private theorem percentLength (acc : String) (c : Char) :
    (pushPercentEncoded acc c).length = acc.length + 3 * c.utf8Size := by
  have size : (String.singleton c).toUTF8.size = c.utf8Size :=
    String.utf8ByteSize_singleton
  have pos := c.utf8Size_pos
  have le := c.utf8Size_le_four
  have cases : c.utf8Size = 1 ∨ c.utf8Size = 2 ∨ c.utf8Size = 3 ∨ c.utf8Size = 4 := by omega
  rcases cases with h | h | h | h <;>
    simp [pushPercentEncoded, ByteArray.foldl, ByteArray.foldlM, ByteArray.foldlM.loop,
      size, h, Nat.reduceSub, String.length_push, Nat.add_assoc]

private theorem bounds (acc : String) (cs : List Char) :
    acc.length + cs.length ≤ (pushUriChars acc cs).length ∧
    (spelled cs = true → (pushUriChars acc cs).toList = acc.toList ++ cs) ∧
    ((pushUriChars acc cs).length = acc.length + cs.length → spelled cs = true) := by
  induction acc, cs using pushUriChars.induct with
  | case1 acc => simp [pushUriChars, spelled]
  | case2 acc a b rest hex ih =>
    have ⟨lo,yes,only⟩ := ih
    simp only [pushUriChars.eq_2, hex, if_true, spelled.eq_2, Bool.true_and, List.length_cons,
      String.length_push] at *
    constructor
    · omega
    constructor
    · intro good
      simpa [List.append_assoc] using yes good
    · intro h
      apply only
      omega
  | case3 acc a b rest bad ih =>
    have lo := ih.1
    have size : "%25".length = 3 := by decide
    simp only [pushUriChars.eq_2, bad, if_false, spelled.eq_2, Bool.and_eq_true,
      List.length_cons, String.length_append, size] at *
    exact ⟨by omega, fun h => False.elim (bad (Bool.and_eq_true.mpr h.1)), fun h => False.elim (by omega)⟩
  | case4 acc c rest shape allowed ih =>
    rw [pushUriChars.eq_3 _ _ _ shape, if_pos allowed, spelled.eq_3 _ _ shape]
    have ⟨lo,yes,only⟩ := ih
    simp only [allowed, Bool.true_and, List.length_cons, String.length_push] at *
    constructor
    · omega
    constructor
    · intro good
      simpa using yes good
    · intro h
      apply only
      omega
  | case5 acc c rest shape bad ih =>
    rw [pushUriChars.eq_3 _ _ _ shape, if_neg bad, spelled.eq_3 _ _ shape]
    have lo := ih.1
    have pos := c.utf8Size_pos
    rw [percentLength] at lo
    simp only [Bool.and_eq_true, List.length_cons]
    exact ⟨by omega, fun h => False.elim (bad (Bool.and_eq_true.mpr h.1)), fun h => False.elim (by omega)⟩

/-- Every legal percent escape retains both hex characters verbatim. Every other
    spelling outside this language strictly grows, so cannot be a fixed point. -/
theorem uriEmitterExact (cs : List Char) :
    pushUriChars "" cs = String.ofList cs ↔ spelled cs = true := by
  constructor
  · intro h
    apply (bounds "" cs).2.2
    simp [h]
  · intro h
    apply String.toList_inj.mp
    simpa using (bounds "" cs).2.1 h

#print axioms uriEmitterExact
end TagBoundary
