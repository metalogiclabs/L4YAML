module
public import PrimitiveLineRead
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge

/-- Every finite real advance run produces its read span; reaching EOF
    contributes an empty read. No arbitrary scanner budget is changed. -/
lemma advances_read {sc : ScannerState} {sp : SurfPos} (corr : ScannerSurfCorr sc sp) (count : Nat) :
    ∃ ending, ScannerSurfCorr (ScannerState.advanceNLoop sc count) ending ∧
      LineRead sp ending sc.line (ScannerState.advanceNLoop sc count).line := by
  induction count generalizing sc sp with
  | zero => unfold ScannerState.advanceNLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ count ih =>
    unfold ScannerState.advanceNLoop
    cases peek : sc.peek? with
    | some c =>
      obtain ⟨middle,atMiddle,first⟩ := advance_read corr peek
      obtain ⟨ending,atEnd,rest⟩ := ih atMiddle
      exact ⟨ending,atEnd,first.trans rest⟩
    | none =>
      have noMore : ¬sc.offset < sc.inputEnd := by
        unfold ScannerState.peek? at peek
        split at peek
        · simp at peek
        · assumption
      have same : sc.advance = sc := by unfold ScannerState.advance; rw [ite_eq_right noMore]
      rw [same]
      exact ih corr

lemma advanceN_read {sc : ScannerState} {sp : SurfPos} (corr : ScannerSurfCorr sc sp) (count : Nat) :
    ∃ ending, ScannerSurfCorr (sc.advanceN count) ending ∧
      LineRead sp ending sc.line (sc.advanceN count).line := by
  unfold ScannerState.advanceN
  exact advances_read corr count

lemma skip_whitespace_loop_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (fuel : Nat) :
    ∃ ending, ScannerSurfCorr (skipWhitespaceLoop sc fuel) ending ∧
      LineRead sp ending sc.line (skipWhitespaceLoop sc fuel).line := by
  induction fuel generalizing sc sp with
  | zero => unfold skipWhitespaceLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold skipWhitespaceLoop
    split
    · rename_i c peek
      split
      · obtain ⟨middle,atMiddle,first⟩ := advance_read corr peek
        obtain ⟨ending,atEnd,rest⟩ := ih atMiddle
        exact ⟨ending,atEnd,first.trans rest⟩
      · exact ⟨sp,corr,LineRead.refl _ _⟩
    · exact ⟨sp,corr,LineRead.refl _ _⟩

lemma skip_whitespace_read {sc : ScannerState} {sp : SurfPos} (corr : ScannerSurfCorr sc sp) :
    ∃ ending, ScannerSurfCorr (skipWhitespace sc) ending ∧
      LineRead sp ending sc.line (skipWhitespace sc).line := by
  unfold skipWhitespace
  exact skip_whitespace_loop_read corr _

lemma skip_spaces_loop_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (fuel : Nat) :
    ∃ ending, ScannerSurfCorr (skipSpacesLoop sc fuel) ending ∧
      LineRead sp ending sc.line (skipSpacesLoop sc fuel).line := by
  induction fuel generalizing sc sp with
  | zero => unfold skipSpacesLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold skipSpacesLoop
    split
    · rename_i peek
      obtain ⟨middle,atMiddle,first⟩ := advance_read corr peek
      obtain ⟨ending,atEnd,rest⟩ := ih atMiddle
      exact ⟨ending,atEnd,first.trans rest⟩
    · exact ⟨sp,corr,LineRead.refl _ _⟩

lemma skip_spaces_read {sc : ScannerState} {sp : SurfPos} (corr : ScannerSurfCorr sc sp) :
    ∃ ending, ScannerSurfCorr (skipSpaces sc) ending ∧
      LineRead sp ending sc.line (skipSpaces sc).line := by
  unfold skipSpaces
  exact skip_spaces_loop_read corr _

lemma comment_text_loop_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (text : String) (fuel : Nat) :
    ∃ ending, ScannerSurfCorr (collectCommentTextLoop sc text fuel).2 ending ∧
      LineRead sp ending sc.line (collectCommentTextLoop sc text fuel).2.line := by
  induction fuel generalizing sc sp text with
  | zero => unfold collectCommentTextLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold collectCommentTextLoop
    split
    · rename_i c peek
      split
      · exact ⟨sp,corr,LineRead.refl _ _⟩
      · obtain ⟨middle,atMiddle,first⟩ := advance_read corr peek
        obtain ⟨ending,atEnd,rest⟩ := ih atMiddle _
        exact ⟨ending,atEnd,first.trans rest⟩
    · exact ⟨sp,corr,LineRead.refl _ _⟩

lemma end_of_line_loop_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (fuel : Nat) :
    ∃ ending, ScannerSurfCorr (skipToEndOfLineLoop sc fuel) ending ∧
      LineRead sp ending sc.line (skipToEndOfLineLoop sc fuel).line := by
  induction fuel generalizing sc sp with
  | zero => unfold skipToEndOfLineLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold skipToEndOfLineLoop
    split
    · rename_i c peek
      split
      · exact ⟨sp,corr,LineRead.refl _ _⟩
      · obtain ⟨middle,atMiddle,first⟩ := advance_read corr peek
        obtain ⟨ending,atEnd,rest⟩ := ih atMiddle
        exact ⟨ending,atEnd,first.trans rest⟩
    · exact ⟨sp,corr,LineRead.refl _ _⟩

lemma end_of_line_read {sc : ScannerState} {sp : SurfPos} (corr : ScannerSurfCorr sc sp) :
    ∃ ending, ScannerSurfCorr (skipToEndOfLine sc) ending ∧
      LineRead sp ending sc.line (skipToEndOfLine sc).line := by
  unfold skipToEndOfLine
  exact end_of_line_loop_read corr _
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
