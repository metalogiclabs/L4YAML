module
public import PreprocessLineRead
public import L4YAML.Proofs.Scanner.ScanStrictCoupling
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.StructureCoupling L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.CloseStaleExplicitKey

/-- Indentation unwinding changes no cursor or line. The original surface
    endpoint survives the actual stack pops; no after-correspondence premise. -/
lemma unwind_loop_at {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (column : Int) (fuel : Nat) :
    ScannerSurfCorr (unwindIndentsLoop sc column fuel) sp ∧
      (unwindIndentsLoop sc column fuel).line = sc.line := by
  induction fuel generalizing sc with
  | zero => unfold unwindIndentsLoop; exact ⟨corr,rfl⟩
  | succ fuel ih =>
    unfold unwindIndentsLoop
    split
    · have emitted := corr_of_emit .blockEnd corr
      have next : ScannerSurfCorr
          { (sc.emit .blockEnd) with indents := sc.indents.pop, pendingKeys := sc.pendingKeys.pop } sp := by
        exact ⟨emitted.chars_from,emitted.col_eq,emitted.end_eq,emitted.input_prefix,
          fun i hi h0 => by
            rw [Array.getElem_pop]
            exact corr.indent_cols_nonneg i (by simp [Array.size_pop] at hi; omega) h0⟩
      exact ih next
    · exact ⟨corr,rfl⟩

lemma unwind_at {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (column : Int) :
    ScannerSurfCorr (unwindIndents sc column) sp ∧ (unwindIndents sc column).line = sc.line := by
  unfold unwindIndents
  exact unwind_loop_at corr column _

lemma save_key_line (sc : ScannerState) : (saveSimpleKey sc).line = sc.line := by
  unfold saveSimpleKey
  split <;> (try split) <;> rfl

/-- Actual complete preprocessing on the content-producing branch. Original
    characters and counters flow through whitespace, comments, newlines,
    indentation unwind and both key-register operations. -/
lemma token_preprocess_read {sc ending : ScannerState} {sp : SurfPos} {c : Char}
    (corr : ScannerSurfCorr sc sp)
    (ok : scanNextToken_preprocess sc = .ok (some (ending,c))) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  unfold scanNextToken_preprocess at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · cases ok
  · rename_i content contentOk
    obtain ⟨finish,atContent,read⟩ := content_read corr contentOk
    split at ok
    · simp at ok
    · split at ok
      · split at ok
        · simp at ok
        · split at ok
          · simp at ok
          · have pair := Except.ok.inj ok
            injection pair with pair
            obtain ⟨stateEq,charEq⟩ := Prod.mk.inj pair
            subst stateEq
            subst charEq
            obtain ⟨atUnwind,sameLine⟩ := unwind_at atContent (↑content.col)
            have reset : ScannerSurfCorr { (unwindIndents content ↑content.col) with needIndentCheck := false } finish :=
              ⟨atUnwind.chars_from,atUnwind.col_eq,atUnwind.end_eq,atUnwind.input_prefix,atUnwind.indent_cols_nonneg⟩
            refine ⟨finish,closeStaleExplicitKey_corr _ _ (saveSimpleKey_corr _ _ reset),?_⟩
            simpa only [closeStaleExplicitKey_line,save_key_line,sameLine] using read
      · split at ok
        · simp at ok
        · split at ok
          · simp at ok
          · have pair := Except.ok.inj ok
            injection pair with pair
            obtain ⟨stateEq,charEq⟩ := Prod.mk.inj pair
            subst stateEq
            subst charEq
            refine ⟨finish,closeStaleExplicitKey_corr _ _ (saveSimpleKey_corr _ _ atContent),?_⟩
            simpa only [closeStaleExplicitKey_line,save_key_line] using read
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
