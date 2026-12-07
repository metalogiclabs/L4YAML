module
public import LoopLineRead
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling

/-- Successful actual indentation/separation consumption produces its read
    certificate. Tab validation only selects a successful real reader. -/
lemma content_whitespace_read {sc ending : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (ok : skipToContentWs sc = .ok ending) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  obtain ⟨spaces,spacesCorr,spacesRead⟩ := skip_spaces_read corr
  obtain ⟨both,bothCorr,whitesRead⟩ := skip_whitespace_read spacesCorr
  have bothRead := spacesRead.trans whitesRead
  obtain ⟨white,whiteCorr,whiteRead⟩ := skip_whitespace_read corr
  unfold skipToContentWs at ok
  split at ok
  · simp only [] at ok
    split at ok
    · split at ok
      · split at ok
        · simp at ok; subst ending; exact ⟨both,bothCorr,bothRead⟩
        · split at ok
          · simp at ok; subst ending; exact ⟨both,bothCorr,bothRead⟩
          · split at ok
            · simp at ok; subst ending; exact ⟨both,bothCorr,bothRead⟩
            · simp at ok
        · simp at ok; subst ending; exact ⟨both,bothCorr,bothRead⟩
      · simp at ok; subst ending; exact ⟨spaces,spacesCorr,spacesRead⟩
    · simp at ok; subst ending; exact ⟨both,bothCorr,bothRead⟩
  · simp at ok; subst ending; exact ⟨white,whiteCorr,whiteRead⟩

/-- Comment side-channel recording leaves the actual read endpoint intact. -/
lemma content_comment_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) :
    ∃ finish, ScannerSurfCorr (skipToContentComment sc) finish ∧
      LineRead sp finish sc.line (skipToContentComment sc).line := by
  have consumed (peek : sc.peek? = some '#') :
      ∃ finish, ScannerSurfCorr
          { (collectCommentTextLoop sc.advance "" (sc.advance.inputEnd-sc.advance.offset)).2 with
            comments := (collectCommentTextLoop sc.advance "" (sc.advance.inputEnd-sc.advance.offset)).2.comments.push
              (sc.currentPos,(collectCommentTextLoop sc.advance "" (sc.advance.inputEnd-sc.advance.offset)).1) } finish ∧
        LineRead sp finish sc.line
          (collectCommentTextLoop sc.advance "" (sc.advance.inputEnd-sc.advance.offset)).2.line := by
    obtain ⟨middle,atMiddle,first⟩ := advance_read corr peek
    obtain ⟨finish,atEnd,rest⟩ := comment_text_loop_read atMiddle "" _
    exact ⟨finish,corr_of_comments_update _ atEnd,first.trans rest⟩
  unfold skipToContentComment
  dsimp only
  split
  · rename_i peek
    split
    · split
      · exact consumed peek
      · exact ⟨sp,corr,LineRead.refl _ _⟩
    · split
      · exact consumed peek
      · exact ⟨sp,corr,LineRead.refl _ _⟩
  · exact ⟨sp,corr,LineRead.refl _ _⟩

/-- Every successful finite actual whitespace/comment/newline loop produces
    the relation. The CRLF internal skip is consumed only through newline_read. -/
lemma content_loop_read {sc ending : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (fuel : Nat)
    (ok : skipToContentLoop sc fuel = .ok ending) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  induction fuel generalizing sc sp with
  | zero =>
    unfold skipToContentLoop at ok
    cases ok
    exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold skipToContentLoop at ok
    split at ok
    · cases ok
    · rename_i whitespace wsOk
      obtain ⟨atWhite,whiteCorr,whiteRead⟩ := content_whitespace_read corr wsOk
      obtain ⟨atComment,commentCorr,commentRead⟩ := content_comment_read whiteCorr
      have prefixRead := whiteRead.trans commentRead
      dsimp only at ok
      split at ok
      · rename_i c peek
        split at ok
        · rename_i isBreak
          obtain ⟨atNewline,newlineCorr,newlineRead⟩ := newline_read commentCorr peek isBreak
          have consumed := prefixRead.trans newlineRead
          split at ok
          · have corr' : ScannerSurfCorr { consumeNewline (skipToContentComment whitespace) with simpleKeyAllowed := true } atNewline :=
              ⟨newlineCorr.chars_from,newlineCorr.col_eq,newlineCorr.end_eq,newlineCorr.input_prefix,newlineCorr.indent_cols_nonneg⟩
            obtain ⟨finish,atEnd,rest⟩ := ih corr' ok
            exact ⟨finish,atEnd,consumed.trans rest⟩
          · obtain ⟨finish,atEnd,rest⟩ := ih newlineCorr ok
            exact ⟨finish,atEnd,consumed.trans rest⟩
        · cases ok
          exact ⟨atComment,commentCorr,prefixRead⟩
      · cases ok
        exact ⟨atComment,commentCorr,prefixRead⟩

lemma content_read {sc ending : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (ok : skipToContent sc = .ok ending) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  unfold skipToContent at ok
  exact content_loop_read corr _ ok
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
