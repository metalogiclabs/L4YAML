module
public import QuotedLineRead
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScalarCoupling

/-- The two actual blank-line loops retain the same scanner state for the
    same fuel. Reuse the established reader instead of a second proof walk. -/
lemma plain_blank_loop_state (sc : ScannerState) (count fuel inputEnd : Nat) :
    (skipBlankLinesLoop sc count fuel inputEnd).2 = (foldQuotedNewlinesLoop sc count fuel).1 := by
  induction fuel generalizing sc count with
  | zero => rfl
  | succ fuel ih =>
    unfold skipBlankLinesLoop foldQuotedNewlinesLoop
    dsimp only
    split <;> (try split) <;> (try split) <;> simp_all only

lemma plain_blank_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (count fuel inputEnd : Nat) :
    ∃ finish, ScannerSurfCorr (skipBlankLinesLoop sc count fuel inputEnd).2 finish ∧
      LineRead sp finish sc.line (skipBlankLinesLoop sc count fuel inputEnd).2.line := by
  rw [plain_blank_loop_state]
  exact quoted_blank_loop_read corr count fuel

lemma block_fold_read {sc ending : ScannerState} {sp : SurfPos} {c : Char} {text : String}
    (corr : ScannerSurfCorr sc sp) (peek : sc.peek? = some c) (isBreak : isLineBreakBool c = true)
    (content : String) (indent inputEnd : Nat)
    (ok : collectPlainScalar_handleBlockLineBreak sc content indent inputEnd = some (text,ending)) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  obtain ⟨atFirst,firstCorr,firstRead⟩ := newline_read corr peek isBreak
  obtain ⟨atBlank,blankCorr,blankRead⟩ := plain_blank_read firstCorr 0 (inputEnd-(consumeNewline sc).offset+1) inputEnd
  obtain ⟨atSpace,spaceCorr,spaceRead⟩ := skip_spaces_read blankCorr
  obtain ⟨finish,atEnd,whiteRead⟩ := skip_whitespace_read spaceCorr
  have read := ((firstRead.trans blankRead).trans spaceRead).trans whiteRead
  unfold collectPlainScalar_handleBlockLineBreak at ok
  dsimp only at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · have state := congrArg Prod.snd (Option.some.inj ok)
      dsimp only [Prod.snd] at state
      rw [←state]
      exact ⟨finish,atEnd,read⟩

/-- Real plain-scalar reads compose only on retained continuation arms.
    Comment lookahead and unsuccessful content extensions return the original
    cursor, for which the produced read is empty. -/
lemma plain_loop_read {sc : ScannerState} {sp : SurfPos} {result : PlainScalarResult}
    (corr : ScannerSurfCorr sc sp) (content spaces : String) (fuel : Nat)
    (inFlow : Bool) (indent inputEnd : Nat)
    (ok : collectPlainScalarLoop sc content spaces fuel inFlow indent inputEnd = .ok result) :
    ∃ finish, ScannerSurfCorr result.state finish ∧ LineRead sp finish sc.line result.state.line := by
  induction fuel generalizing sc sp content spaces with
  | zero =>
    unfold collectPlainScalarLoop at ok
    cases ok
    exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold collectPlainScalarLoop at ok
    split at ok
    · cases ok
      exact ⟨sp,corr,LineRead.refl _ _⟩
    · rename_i c peek
      split at ok
      · rename_i terminated termOk
        cases ok
        have state := terminates_state_eq c sc content spaces inFlow result termOk
        rw [state]
        exact ⟨sp,corr,LineRead.refl _ _⟩
      · split at ok
        · rename_i isBreak
          split at ok
          · simp only [bind,Except.bind] at ok
            split at ok
            · cases ok
            · rename_i folded foldOk
              obtain ⟨atFold,foldCorr,foldRead⟩ := quoted_fold_read corr peek isBreak foldOk
              split at ok
              · cases ok
                exact ⟨sp,corr,LineRead.refl _ _⟩
              · split at ok
                · cases ok
                · generalize innerOk : collectPlainScalarLoop _ _ "" fuel inFlow indent inputEnd = inner at ok
                  cases inner with
                  | error err => cases ok
                  | ok kept =>
                    dsimp only at ok
                    split at ok
                    · cases ok
                      exact ⟨sp,corr,LineRead.refl _ _⟩
                    · cases ok
                      obtain ⟨finish,atEnd,rest⟩ := ih foldCorr _ _ innerOk
                      exact ⟨finish,atEnd,foldRead.trans rest⟩
          · split at ok
            · cases ok
              exact ⟨sp,corr,LineRead.refl _ _⟩
            · rename_i pair blockOk
              obtain ⟨atFold,foldCorr,foldRead⟩ := block_fold_read corr peek isBreak content indent inputEnd blockOk
              split at ok
              · cases ok
                exact ⟨sp,corr,LineRead.refl _ _⟩
              · generalize innerOk : collectPlainScalarLoop _ _ "" fuel inFlow indent inputEnd = inner at ok
                cases inner with
                | error err => cases ok
                | ok kept =>
                  dsimp only at ok
                  split at ok
                  · cases ok
                    exact ⟨sp,corr,LineRead.refl _ _⟩
                  · cases ok
                    obtain ⟨finish,atEnd,rest⟩ := ih foldCorr _ _ innerOk
                    exact ⟨finish,atEnd,foldRead.trans rest⟩
        · split at ok
          · obtain ⟨atAdvance,advanceCorr,first⟩ := advance_read corr peek
            obtain ⟨finish,atEnd,rest⟩ := ih advanceCorr _ _ ok
            exact ⟨finish,atEnd,first.trans rest⟩
          · split at ok
            · cases ok
              exact ⟨sp,corr,LineRead.refl _ _⟩
            · obtain ⟨atAdvance,advanceCorr,first⟩ := advance_read corr peek
              obtain ⟨finish,atEnd,rest⟩ := ih advanceCorr _ _ ok
              exact ⟨finish,atEnd,first.trans rest⟩

lemma plain_read {sc ending : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (ok : scanPlainScalar sc = .ok ending) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  unfold scanPlainScalar at ok
  simp only [bind,Except.bind] at ok
  split at ok
  · cases ok
  · rename_i result loopOk
    cases ok
    obtain ⟨finish,atEnd,read⟩ := plain_loop_read corr "" "" _ _ _ _ loopOk
    exact ⟨finish,corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ atEnd),read⟩
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
