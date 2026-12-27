import L4YAML.Proofs.Output.IndexedEmitterScannability.Basic
import L4YAML.Proofs.Coupling.CouplingBridge
import L4YAML.Proofs.Serialization.TraceOf.Node
import L4YAML.Scanner.SimpleKey
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Indexed L4YAML.Proofs.Indexed.EmitterScannability.Basic
namespace ImplicitKeyAudit

/-- Count characters with the actual cursor. In particular, no assumption
    about a unique BOM interpretation at two independent endpoints. -/
theorem advanceWidth (mid rest : List Char) (s : ScannerState)
    (h : ScannerSurfCorr s ⟨mid ++ rest, s.col⟩)
    (one : ∀ c ∈ mid, (c == '\n' || c == '\r') = false) :
    ScannerSurfCorr (s.advanceN mid.length) ⟨rest, s.col + mid.length⟩ ∧
      (s.advanceN mid.length).line = s.line := by
  induction mid generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons c mid ih =>
    have pair := one c (by simp)
    simp at pair
    have more : s.offset < s.inputEnd := by
      rw [h.end_eq]
      cases h.chars_from with
      | cons _ hlt _ _ _ _ => exact hlt
    have n := advance_non_newline_corr s c (mid ++ rest) h more pair.1 pair.2
    have l : s.advance.line = s.line := by
      cases h.chars_from with
      | cons _ _ _ _ hc _ =>
        exact advance_line_non_newline s more (by rw [hc]; simp [pair.1]) (by rw [hc]; simp [pair.2])
    have eq : s.col + 1 = s.advance.col := n.col_eq
    rw [eq] at n
    obtain ⟨corr, ln⟩ := ih s.advance n (fun x hx => one x (by simp [hx]))
    have a : s.advanceN (c :: mid).length = s.advance.advanceN mid.length := rfl
    rw [a, List.length_cons, show s.col + (mid.length + 1) = s.advance.col + mid.length by omega]
    exact ⟨corr, ln.trans l⟩

theorem cursorSpan (s : ScannerState) (a b : SurfPos) (mid : List Char)
    (h : ScannerSurfCorr s a) (consumed : a.chars = mid ++ b.chars)
    (one : KeyOneLine a b) :
    ImplicitKeySpan a b ↔ (s.advanceN mid.length).col ≤ s.col + 1024 := by
  have noBreak : ∀ ch ∈ mid, (ch == '\n' || ch == '\r') = false := by
    simp [KeyOneLine, consumed] at one
    exact one
  have e : a = ⟨mid ++ b.chars, s.col⟩ := by
    rw [← consumed, ← h.col_eq]
  have width := (advanceWidth mid b.chars s (e ▸ h) noBreak).1.col_eq
  rw [← width]
  simp [ImplicitKeySpan, consumed]
theorem advanceWidthIx {input : String} (mid rest : List Char) (s : IxCursor input)
    (h : CursorSurfCorrIx s ⟨mid ++ rest, s.pos.col⟩)
    (one : ∀ c ∈ mid, (c == '\n' || c == '\r') = false) :
    CursorSurfCorrIx (s.advanceN mid.length) ⟨rest, s.pos.col + mid.length⟩ ∧
      (s.advanceN mid.length).pos.line = s.pos.line := by
  induction mid generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons c mid ih =>
    have pair := one c (by simp)
    simp at pair
    have more : s.pos.offset < input.utf8ByteSize := by
      cases h.chars_from with
      | cons _ hlt _ _ _ _ => exact hlt
    have n := advance_non_newline_corrIx s c (mid ++ rest) h more pair.1 pair.2
    have l : s.advance.pos.line = s.pos.line := by
      cases h.chars_from with
      | cons _ _ _ _ hc _ =>
        exact advance_line_non_newline_ix s more (by rw [hc]; simp [pair.1]) (by rw [hc]; simp [pair.2])
    have eq : s.pos.col + 1 = s.advance.pos.col := n.col_eq
    rw [eq] at n
    obtain ⟨corr, ln⟩ := ih s.advance n (fun x hx => one x (by simp [hx]))
    have a : s.advanceN (c :: mid).length = s.advance.advanceN mid.length := rfl
    rw [a, List.length_cons, show s.pos.col + (mid.length + 1) = s.advance.pos.col + mid.length by omega]
    exact ⟨corr, ln.trans l⟩

/-- No restriction on the number of bytes in each character, the preceding
    column, nested delimiters, or the length of the remaining input. -/
theorem bothWidths (s : ScannerState) (i : IxCursor s.input)
    (a b : SurfPos) (mid : List Char)
    (h : ScannerSurfCorr s a) (hi : CursorSurfCorrIx i a)
    (consumed : a.chars = mid ++ b.chars) (one : KeyOneLine a b) :
    (ImplicitKeySpan a b ↔ (s.advanceN mid.length).col ≤ s.col + 1024) ∧
    (ImplicitKeySpan a b ↔ (i.advanceN mid.length).pos.col ≤ i.pos.col + 1024) ∧
    (s.advanceN mid.length).col = (i.advanceN mid.length).pos.col := by
  have noBreak : ∀ ch ∈ mid, (ch == '\n' || ch == '\r') = false := by
    simp [KeyOneLine, consumed] at one
    exact one
  have e : a = ⟨mid ++ b.chars, s.col⟩ := by rw [← consumed, ← h.col_eq]
  have ei : a = ⟨mid ++ b.chars, i.pos.col⟩ := by rw [← consumed, ← hi.col_eq]
  have x := (advanceWidth mid b.chars s (e ▸ h) noBreak).1.col_eq
  have y := (advanceWidthIx mid b.chars i (ei ▸ hi) noBreak).1.col_eq
  refine ⟨cursorSpan s a b mid h consumed one, ?_, ?_⟩
  · rw [← y]
    simp [ImplicitKeySpan, consumed]
  · rw [← x, ← y, ← h.col_eq, ← hi.col_eq]
#print axioms cursorSpan
#print axioms advanceWidth
#print axioms advanceWidthIx
#print axioms bothWidths
end ImplicitKeyAudit
