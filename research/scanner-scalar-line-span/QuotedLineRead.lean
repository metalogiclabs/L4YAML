module
public import EscapeLineRead
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScalarCoupling

/-- All actual successful double-quoted loop paths, including escaped
    CRLF and both protected-content fold arms, produce their read span. -/
lemma double_loop_read {sc ending : ScannerState} {sp : SurfPos} {text : String}
    (corr : ScannerSurfCorr sc sp) (content : String) (fuel : Nat)
    (start : YamlPos) (inFlow : Bool) (indent : Int) (inputEnd protectedLen : Nat)
    (ok : collectDoubleQuotedLoop sc content fuel start inFlow indent inputEnd protectedLen = .ok (text,ending)) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  induction fuel generalizing sc sp content protectedLen with
  | zero => simp [collectDoubleQuotedLoop] at ok
  | succ fuel ih =>
    unfold collectDoubleQuotedLoop at ok
    split at ok
    · cases ok
    · simp only [Except.ok.injEq,Prod.mk.injEq] at ok
      obtain ⟨_,rfl⟩ := ok
      exact advance_read corr (by assumption)
    · obtain ⟨atAdvance,advanceCorr,first⟩ := advance_read corr (by assumption)
      dsimp only at ok
      split at ok
      · split at ok
        · simp only [bind,Except.bind] at ok
          split at ok
          · cases ok
          · rename_i folded foldOk
            obtain ⟨atFold,foldCorr,foldRead⟩ := quoted_fold_read advanceCorr (by assumption) (by assumption) foldOk
            repeat' split at ok
            all_goals first
              | contradiction
              | (obtain ⟨finish,atEnd,rest⟩ := ih foldCorr _ _ ok
                 exact ⟨finish,atEnd,(first.trans foldRead).trans rest⟩)
        · simp only [bind,Except.bind] at ok
          split at ok
          · cases ok
          · rename_i escaped escapeOk
            obtain ⟨atEscape,escapeCorr,escapeRead⟩ := escape_read advanceCorr escapeOk
            obtain ⟨finish,atEnd,rest⟩ := ih escapeCorr _ _ ok
            exact ⟨finish,atEnd,(first.trans escapeRead).trans rest⟩
      · cases ok
    · split at ok
      · simp only [bind,Except.bind] at ok
        split at ok
        · cases ok
        · rename_i folded foldOk
          obtain ⟨atFold,foldCorr,foldRead⟩ := quoted_fold_read corr (by assumption) (by assumption) foldOk
          split at ok
          · simp at ok
          · split at ok
            · simp at ok
            · split at ok <;>
              · obtain ⟨finish,atEnd,rest⟩ := ih foldCorr _ _ ok
                exact ⟨finish,atEnd,foldRead.trans rest⟩
      · split at ok
        · simp at ok
        · obtain ⟨atAdvance,advanceCorr,first⟩ := advance_read corr (by assumption)
          obtain ⟨finish,atEnd,rest⟩ := ih advanceCorr _ _ ok
          exact ⟨finish,atEnd,first.trans rest⟩

lemma single_loop_read {sc ending : ScannerState} {sp : SurfPos} {text : String}
    (corr : ScannerSurfCorr sc sp) (content : String) (fuel : Nat)
    (start : YamlPos) (inFlow : Bool) (indent : Int) (inputEnd : Nat)
    (ok : collectSingleQuotedLoop sc content fuel start inFlow indent inputEnd = .ok (text,ending)) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  induction fuel generalizing sc sp content with
  | zero => simp [collectSingleQuotedLoop] at ok
  | succ fuel ih =>
    unfold collectSingleQuotedLoop at ok
    split at ok
    · cases ok
    · obtain ⟨atAdvance,advanceCorr,first⟩ := advance_read corr (by assumption)
      dsimp only at ok
      split at ok
      · obtain ⟨atSecond,secondCorr,second⟩ := advance_read advanceCorr (by assumption)
        obtain ⟨finish,atEnd,rest⟩ := ih secondCorr _ ok
        exact ⟨finish,atEnd,(first.trans second).trans rest⟩
      · simp only [Except.ok.injEq,Prod.mk.injEq] at ok
        obtain ⟨_,rfl⟩ := ok
        exact ⟨atAdvance,advanceCorr,first⟩
    · split at ok
      · simp only [bind,Except.bind] at ok
        split at ok
        · cases ok
        · rename_i folded foldOk
          obtain ⟨atFold,foldCorr,foldRead⟩ := quoted_fold_read corr (by assumption) (by assumption) foldOk
          split at ok
          · simp at ok
          · split at ok
            · simp at ok
            · obtain ⟨finish,atEnd,rest⟩ := ih foldCorr _ ok
              exact ⟨finish,atEnd,foldRead.trans rest⟩
      · split at ok
        · simp at ok
        · obtain ⟨atAdvance,advanceCorr,first⟩ := advance_read corr (by assumption)
          obtain ⟨finish,atEnd,rest⟩ := ih advanceCorr _ ok
          exact ⟨finish,atEnd,first.trans rest⟩

/-- Top-level quote wrappers retain the loop endpoint. Trailing validation
    probes return Unit and do not contribute a retained input read. -/
lemma double_read {sc ending : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (peek : sc.peek? = some '"')
    (ok : scanDoubleQuoted sc = .ok ending) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  obtain ⟨atAdvance,advanceCorr,first⟩ := advance_read corr peek
  unfold scanDoubleQuoted at ok
  simp only [bind,Except.bind] at ok
  split at ok
  · cases ok
  · rename_i pair loopOk
    obtain ⟨text,closed⟩ := pair
    dsimp only at loopOk ok
    obtain ⟨finish,atEnd,rest⟩ := double_loop_read advanceCorr "" _ _ _ _ _ _ loopOk
    have read := first.trans rest
    split at ok
    · split at ok
      · simp at ok
      · cases ok
        exact ⟨finish,corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ atEnd),read⟩
    · cases ok
      exact ⟨finish,corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ atEnd),read⟩

lemma single_read {sc ending : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (peek : sc.peek? = some '\'')
    (ok : scanSingleQuoted sc = .ok ending) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  obtain ⟨atAdvance,advanceCorr,first⟩ := advance_read corr peek
  unfold scanSingleQuoted at ok
  simp only [bind,Except.bind] at ok
  split at ok
  · cases ok
  · rename_i pair loopOk
    obtain ⟨text,closed⟩ := pair
    dsimp only at loopOk ok
    obtain ⟨finish,atEnd,rest⟩ := single_loop_read advanceCorr "" _ _ _ _ _ loopOk
    have read := first.trans rest
    split at ok
    · split at ok
      · simp at ok
      · cases ok
        exact ⟨finish,corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ atEnd),read⟩
    · cases ok
      exact ⟨finish,corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ atEnd),read⟩
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
