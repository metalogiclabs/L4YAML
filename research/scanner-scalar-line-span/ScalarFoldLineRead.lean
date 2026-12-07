module
public import LoopLineRead
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge

/-- A speculative whitespace probe contributes nothing when the blank-line
    loop returns its saved state. Only actually retained reads are composed. -/
lemma quoted_blank_loop_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (count fuel : Nat) :
    ∃ finish, ScannerSurfCorr (foldQuotedNewlinesLoop sc count fuel).1 finish ∧
      LineRead sp finish sc.line (foldQuotedNewlinesLoop sc count fuel).1.line := by
  induction fuel generalizing sc sp count with
  | zero => unfold foldQuotedNewlinesLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold foldQuotedNewlinesLoop
    dsimp only
    split
    · rename_i c peek
      split
      · rename_i isBreak
        split
        · exact ⟨sp,corr,LineRead.refl _ _⟩
        · obtain ⟨atWhite,whiteCorr,whiteRead⟩ := skip_whitespace_read corr
          obtain ⟨atNewline,newlineCorr,newlineRead⟩ := newline_read whiteCorr peek isBreak
          obtain ⟨finish,atEnd,rest⟩ := ih newlineCorr (count+1)
          exact ⟨finish,atEnd,(whiteRead.trans newlineRead).trans rest⟩
      · exact ⟨sp,corr,LineRead.refl _ _⟩
    · exact ⟨sp,corr,LineRead.refl _ _⟩

/-- A successful actual scalar fold produces the whole consumed read. The
    continuation indentation checks only filter the actual endpoint. -/
lemma quoted_fold_read {sc ending : ScannerState} {sp : SurfPos} {c : Char} {text : String}
    (corr : ScannerSurfCorr sc sp) (peek : sc.peek? = some c)
    (isBreak : isLineBreakBool c = true)
    (ok : foldQuotedNewlines sc = .ok (text,ending)) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  obtain ⟨atFirst,firstCorr,firstRead⟩ := newline_read corr peek isBreak
  obtain ⟨atBlank,blankCorr,blankRead⟩ := quoted_blank_loop_read firstCorr 0 (sc.inputEnd-(consumeNewline sc).offset+1)
  obtain ⟨atSpaces,spaceCorr,spaceRead⟩ := skip_spaces_read blankCorr
  obtain ⟨finish,atEnd,whiteRead⟩ := skip_whitespace_read spaceCorr
  have fullRead := ((firstRead.trans blankRead).trans spaceRead).trans whiteRead
  unfold foldQuotedNewlines at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok
    · simp at ok
    · split at ok <;>
      · have state := congrArg Prod.snd (Except.ok.inj ok)
        dsimp only [Prod.snd] at state
        rw [←state]
        exact ⟨finish,atEnd,fullRead⟩
  · split at ok <;>
    · have state := congrArg Prod.snd (Except.ok.inj ok)
      dsimp only [Prod.snd] at state
      rw [←state]
      exact ⟨finish,atEnd,fullRead⟩
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
