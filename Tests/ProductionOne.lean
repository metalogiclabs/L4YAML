import L4YAML.Proofs.Coupling.ScannerCoupling
open L4YAML L4YAML.Scanner L4YAML.CharPredicates L4YAML.Proofs.ScannerCoupling
namespace TextAudit
/-- Direct transcription of https://yaml.org/spec/1.2.2/#51-character-set
    using code points for the two line breaks. -/
def production1 (c : Char) : Prop :=
  c = '\t' ∨ c = '\x0a' ∨ c = '\x0d' ∨ (0x20 ≤ c.val ∧ c.val ≤ 0x7e) ∨
  c = '\u0085' ∨ (0xa0 ≤ c.val ∧ c.val ≤ 0xd7ff) ∨
  (0xe000 ≤ c.val ∧ c.val ≤ 0xfffd) ∨ (0x10000 ≤ c.val ∧ c.val ≤ 0x10ffff)

theorem spec1 (c : Char) : isCPrintableBool c = true ↔ production1 c := by
  rw [isCPrintable_iff]
  simp only [production1, isCPrintableProp, isLineBreakProp, isLineFeedProp,
    isCarriageReturnProp, isPrintableProp, beq_iff_eq, ge_iff_le]
  grind only

theorem missingExactly (c : Char) :
    (production1 c ∧ ¬ isPrintableProp c) ↔ c = '\n' ∨ c = '\r' := by
  rw [← spec1, isCPrintable_iff]
  constructor
  · rintro ⟨p, h⟩
    simpa [isLineBreakProp, isLineFeedProp, isCarriageReturnProp] using p.resolve_right h
  · rintro (rfl | rfl) <;> unfold isCPrintableProp isLineBreakProp
    all_goals unfold isLineFeedProp isCarriageReturnProp
    all_goals decide

theorem spec27 (c : Char) :
    isNbCharBool c = true ↔ production1 c ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '\uFEFF' := by
  rw [← spec1]
  simp [isCPrintableBool, isNbCharBool, isLineBreakBool, isLineFeedBool, isCarriageReturnBool]
  grind only

#print axioms spec1
#print axioms missingExactly
#print axioms spec27

/-- A directive tail may now stop before a forbidden non-break character. -/
theorem oldStopFalse :
    ¬ (∀ sc : ScannerState, let s := skipToEndOfLine sc
       s.peek? = none ∨ ∃ c, s.peek? = some c ∧ isLineBreakBool c = true) := by
  intro h
  have he : (skipToEndOfLine (ScannerState.mk' "\x01")).peek? = some '\x01' := by decide +kernel
  specialize h (ScannerState.mk' "\x01")
  simp [he, isLineBreakBool, isLineFeedBool, isCarriageReturnBool] at h

theorem stopOutsideBody (sc : ScannerState) (fuel : Nat)
    (hf : sc.inputEnd - sc.offset ≤ fuel) :
    let s := skipToEndOfLineLoop sc fuel
    s.peek? = none ∨ ∃ c, s.peek? = some c ∧ isNbCharBool c = false := by
  induction fuel generalizing sc with
  | zero =>
    simp only [skipToEndOfLineLoop]
    left
    unfold ScannerState.peek?
    split
    · omega
    · rfl
  | succ fuel ih =>
    simp only [skipToEndOfLineLoop]
    split
    · rename_i c hpeek
      split
      · rename_i h
        exact Or.inr ⟨c, hpeek, by simpa using h⟩
      · exact ih sc.advance (advance_fuel_budget sc fuel (peek_some_hasMore sc c hpeek) hf)
    · exact Or.inl ‹_›

/-- Necessary and sufficient extra condition to recover break/EOF. -/
theorem stopIff (sc : ScannerState) :
    let s := skipToEndOfLine sc
    (s.peek? = none ∨ ∃ c, s.peek? = some c ∧ isLineBreakBool c = true) ↔
      ∀ c, s.peek? = some c → isCPrintableBool c = true ∧ c ≠ '\uFEFF' := by
  dsimp only
  constructor
  · rintro (e | ⟨c, e, h⟩) d hd
    · simp [e] at hd
    · simp [e] at hd
      subst d
      simp [isLineBreakBool, isLineFeedBool, isCarriageReturnBool] at h
      rcases h with rfl | rfl <;> decide
  · intro h
    rcases stopOutsideBody sc _ (Nat.le_refl _) with e | ⟨c,e,hc⟩
    · exact .inl e
    · obtain ⟨hp, hn⟩ := h c e
      refine .inr ⟨c,e,?_⟩
      by_cases hbr : isLineBreakBool c = true
      · exact hbr
      simp [isCPrintableBool, hbr] at hp
      simp [isNbCharBool, hbr, hp, hn] at hc
#print axioms oldStopFalse
#print axioms stopOutsideBody
#print axioms stopIff
end TextAudit
