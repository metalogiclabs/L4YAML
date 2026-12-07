module
public import TokenPreprocessLineRead
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge

/-- Universal real advance, including its unchanged EOF branch. -/
lemma advance_any_read {sc : ScannerState} {sp : SurfPos} (corr : ScannerSurfCorr sc sp) :
    ∃ finish, ScannerSurfCorr sc.advance finish ∧ LineRead sp finish sc.line sc.advance.line := by
  simpa only [ScannerState.advanceNLoop] using advances_read corr 1

lemma anchor_name_loop_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (name : String) (fuel : Nat) :
    ∃ finish, ScannerSurfCorr (collectAnchorNameLoop sc name fuel).2 finish ∧
      LineRead sp finish sc.line (collectAnchorNameLoop sc name fuel).2.line := by
  induction fuel generalizing sc sp name with
  | zero => unfold collectAnchorNameLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold collectAnchorNameLoop
    split
    · split
      · obtain ⟨middle,atMiddle,first⟩ := advance_any_read corr
        obtain ⟨finish,atEnd,rest⟩ := ih atMiddle _
        exact ⟨finish,atEnd,first.trans rest⟩
      · exact ⟨sp,corr,LineRead.refl _ _⟩
    · exact ⟨sp,corr,LineRead.refl _ _⟩

lemma anchor_alias_read {sc ending : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (anchor : Bool)
    (ok : scanAnchorOrAlias sc anchor = .ok ending) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  obtain ⟨middle,atMiddle,first⟩ := advance_any_read corr
  obtain ⟨finish,atEnd,rest⟩ := anchor_name_loop_read atMiddle "" _
  unfold scanAnchorOrAlias at ok
  dsimp only at ok
  split at ok
  · cases ok
  · cases ok
    exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,first.trans rest⟩

lemma verbatim_loop_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (uri : String) (fuel : Nat) :
    ∃ finish, ScannerSurfCorr (collectVerbatimTagLoop sc uri fuel).2.2 finish ∧
      LineRead sp finish sc.line (collectVerbatimTagLoop sc uri fuel).2.2.line := by
  induction fuel generalizing sc sp uri with
  | zero => unfold collectVerbatimTagLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold collectVerbatimTagLoop
    split
    · exact advance_any_read corr
    · split
      · obtain ⟨middle,atMiddle,first⟩ := advance_any_read corr
        obtain ⟨finish,atEnd,rest⟩ := ih atMiddle _
        exact ⟨finish,atEnd,first.trans rest⟩
      · exact ⟨sp,corr,LineRead.refl _ _⟩
    · exact ⟨sp,corr,LineRead.refl _ _⟩

lemma tag_suffix_loop_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (text : String) (fuel : Nat) :
    ∃ finish, ScannerSurfCorr (collectTagSuffixLoop sc text fuel).2 finish ∧
      LineRead sp finish sc.line (collectTagSuffixLoop sc text fuel).2.line := by
  induction fuel generalizing sc sp text with
  | zero => unfold collectTagSuffixLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold collectTagSuffixLoop
    split
    · split
      · obtain ⟨middle,atMiddle,first⟩ := advance_any_read corr
        obtain ⟨finish,atEnd,rest⟩ := ih atMiddle _
        exact ⟨finish,atEnd,first.trans rest⟩
      · exact ⟨sp,corr,LineRead.refl _ _⟩
    · exact ⟨sp,corr,LineRead.refl _ _⟩

lemma tag_handle_loop_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (text : String) (fuel : Nat) :
    ∃ finish, ScannerSurfCorr (collectTagHandleLoop sc text fuel).2.2 finish ∧
      LineRead sp finish sc.line (collectTagHandleLoop sc text fuel).2.2.line := by
  induction fuel generalizing sc sp text with
  | zero => unfold collectTagHandleLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ fuel ih =>
    unfold collectTagHandleLoop
    split
    · exact advance_any_read corr
    · split
      · obtain ⟨middle,atMiddle,first⟩ := advance_any_read corr
        obtain ⟨finish,atEnd,rest⟩ := ih atMiddle _
        exact ⟨finish,atEnd,first.trans rest⟩
      · exact ⟨sp,corr,LineRead.refl _ _⟩
    · exact ⟨sp,corr,LineRead.refl _ _⟩

lemma verbatim_tag_read {sc ending : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (start : YamlPos)
    (ok : scanVerbatimTag sc start = .ok ending) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  obtain ⟨middle,atMiddle,first⟩ := advance_any_read corr
  obtain ⟨finish,atEnd,rest⟩ := verbatim_loop_read atMiddle "" _
  unfold scanVerbatimTag at ok
  dsimp only at ok
  split at ok
  · cases ok
  · split at ok
    · cases ok
    · cases ok
      exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,first.trans rest⟩

lemma secondary_tag_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (start : YamlPos) :
    ∃ finish, ScannerSurfCorr (scanSecondaryTag sc start) finish ∧
      LineRead sp finish sc.line (scanSecondaryTag sc start).line := by
  unfold scanSecondaryTag
  obtain ⟨middle,atMiddle,first⟩ := advance_any_read corr
  obtain ⟨finish,atEnd,rest⟩ := tag_suffix_loop_read atMiddle "" _
  exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,first.trans rest⟩

lemma named_tag_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (start : YamlPos) (inputEnd : Nat) :
    ∃ finish, ScannerSurfCorr (scanNamedTag sc start inputEnd) finish ∧
      LineRead sp finish sc.line (scanNamedTag sc start inputEnd).line := by
  unfold scanNamedTag
  dsimp only
  obtain ⟨middle,atMiddle,first⟩ := tag_handle_loop_read corr "" _
  split
  · obtain ⟨finish,atEnd,rest⟩ := tag_suffix_loop_read atMiddle "" _
    exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,first.trans rest⟩
  · obtain ⟨finish,atEnd,rest⟩ := tag_suffix_loop_read atMiddle _ _
    exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,first.trans rest⟩

lemma tag_read {sc ending : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (ok : scanTag sc = .ok ending) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  obtain ⟨middle,atMiddle,first⟩ := advance_any_read corr
  unfold scanTag at ok
  dsimp only at ok
  split at ok
  · simp only [bind,Except.bind] at ok
    generalize verbatimOk : scanVerbatimTag sc.advance sc.currentPos = result at ok
    cases result with
    | error err => cases ok
    | ok kept =>
      dsimp only at ok
      cases ok
      obtain ⟨finish,atEnd,rest⟩ := verbatim_tag_read atMiddle sc.currentPos verbatimOk
      exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,first.trans rest⟩
  · cases ok
    obtain ⟨finish,atEnd,rest⟩ := secondary_tag_read atMiddle sc.currentPos
    exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,first.trans rest⟩
  · cases ok
    obtain ⟨finish,atEnd,rest⟩ := named_tag_read atMiddle sc.currentPos sc.inputEnd
    exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,first.trans rest⟩
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
