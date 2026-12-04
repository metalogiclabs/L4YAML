import L4YAML.Output.Dump
open L4YAML L4YAML.Dump
namespace TagBoundary

/-- Lexical language of URI bodies, counting a percent escape as one unit. -/
def spelled : List Char → Bool
  | [] => true
  | '%' :: a :: b :: tail => a.isHexDigit && b.isHexDigit && spelled tail
  | c :: tail => (c != '%' && CharPredicates.isUriCharBool c) && spelled tail

private theorem foldLength (f : String → UInt8 → String)
    (step : ∀ acc b, (f acc b).length = acc.length + 3)
    (bytes : ByteArray) (acc : String) :
    (bytes.foldl f acc).length = acc.length + 3 * bytes.size := by
  have loop (fuel k : Nat) (a : String) (fits : k + fuel = bytes.size) :
      (ByteArray.foldlM.loop (m := Id) f bytes bytes.size (Nat.le_refl _) fuel k a).length =
        a.length + 3 * fuel := by
    induction fuel generalizing k a with
    | zero =>
      have stop : ¬ k < bytes.size := by omega
      simp [ByteArray.foldlM.loop, stop] <;> rfl
    | succ n ih =>
      have more : k < bytes.size := by omega
      rw [ByteArray.foldlM.loop]
      rw [dif_pos more]
      change (ByteArray.foldlM.loop (m := Id) f bytes bytes.size _ n (k+1) (f a bytes[k])).length = _
      rw [ih (k+1) _ (by omega), step]
      omega
  simpa only [ByteArray.foldl, ByteArray.foldlM, dif_pos (Nat.le_refl _), Nat.sub_zero,
    Id.run, pure, Pure.pure] using loop bytes.size 0 acc (Nat.zero_add _)

private theorem percentLength (acc : String) (c : Char) :
    (pushPercentEncoded acc c).length = acc.length + 3 * c.utf8Size := by
  unfold pushPercentEncoded
  rw [foldLength _ (by intros; simp [Nat.add_assoc])]
  change acc.length + 3 * (String.singleton c).utf8ByteSize = _
  rw [String.utf8ByteSize_singleton]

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
    rw [pushUriChars.eq_2, if_neg bad, spelled.eq_2, Bool.eq_false_iff.mpr bad]
    simp only [Bool.false_and, Bool.false_eq_true, false_implies, and_true, imp_false, List.length_cons,
      String.length_append, size] at *
    exact ⟨by omega, by simp_all <;> omega⟩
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
    rw [Bool.eq_false_iff.mpr bad]
    simp only [Bool.false_and, Bool.false_eq_true, false_implies, and_true, imp_false, List.length_cons] at *
    exact ⟨by omega, by simp_all <;> omega⟩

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

/-- On legal URI spellings, equality of output bodies implies equality of inputs. -/
theorem uriEmitterInjectiveOnLegal (xs ys : List Char)
    (hx : spelled xs = true) (hy : spelled ys = true)
    (same : pushUriChars "" xs = pushUriChars "" ys) : xs = ys := by
  rw [(uriEmitterExact xs).mpr hx, (uriEmitterExact ys).mpr hy] at same
  simpa using congrArg String.toList same

/-- Programmatic strings outside the legal spelling domain collide with legal spellings. -/
theorem storedTagCollision :
    ("a b" : String) ≠ "a%20b" ∧ tagProperty "a b" = tagProperty "a%20b" := by decide

#print axioms uriEmitterExact
#print axioms uriEmitterInjectiveOnLegal
#print axioms storedTagCollision
end TagBoundary
