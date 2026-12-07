import ActualScalarKeyRead
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.CursorSpan L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.TraceOf.LineSpan
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- A real preprocess to ':' after an unbroken actual content span produces
its optional inline separation. No written whitespace/inline-key fixture. -/
lemma content_inline_colon {sc prep : ScannerState} {first gram scan colon value : SurfPos}
    {n : Nat} {events : List Event}
    (content : TFlowContent n .flowOut first gram events) (whites : GStar SSWhite gram scan)
    (corr : ScannerSurfCorr sc scan)
    (gate : gram=scan → sc.col≠0 → ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek?=some '#'))
    (walk : scanNextToken_preprocess sc = .ok (some (prep,':')))
    (prepared : ScannerSurfCorr prep colon) (token : GLit ':' colon value)
    (unbroken : ¬ BreakBetween first colon) : GOpt SSeparateInLine gram colon := by
  obtain ⟨line,whiteEnd,actual,split,white,_,atActual,stopped,_⟩ :=
    preprocess_some_ssl_comments_landing sc scan prep ':' corr walk whites gate
  have actualEq : actual = colon := ScannerSurfCorr_unique atActual prepared
  subst actual
  have whiteEq : whiteEnd = colon := by
    rcases stopped with same | eof
    · exact same.symm
    · rw [preprocess_some_peek walk] at eof
      cases eof
  subst whiteEnd
  have colonSuffix : colon.chars <:+ line.chars := gstar_suffix (fun _ _ => sswhite_suffix) white
  rcases split with landed | inline
  · obtain ⟨comments,_,_⟩ := landed
    rcases sslComments_inline_or_breakOrEnd comments with zero | residue
    · have positive := flowContent_col_pos content.to_surface
      omega
    · rcases residue with broken | eof
      · exact (unbroken (breakBetween_extend_left (sFlowContent_suffix content.to_surface)
          (breakBetween_extend_right colonSuffix broken))).elim
      · have empty : colon.chars = [] := by
          unfold atEnd at eof
          rw [eof] at colonSuffix
          exact List.eq_nil_of_suffix_nil colonSuffix
        cases token
        cases empty
  · rw [inline.1] at white
    exact L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep (gstar_append whites white)

/-- The CURRENT saved-position reading plus the real live nonempty colon
produces an implicit key at its actual delimiter. Original key identity,
same-line/no-break and inline separation are conclusions,not caller
semantic premises. This reuses the qualified original-frame/path helpers. -/
lemma SavedScalarRead.actual_colon_key {sc prep after : ScannerState} {first : SurfPos}
    (current : SavedScalarRead sc first)
    (walk : scanNextToken_preprocess sc = .ok (some (prep,':'))) (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ':' = .ok (some after))
    (live : (scanValueClearKey (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)).simpleKey.possible = true)
    (nonempty : prep.simpleKey.pos.offset < prep.offset) :
    ∃ colon value, ScannerSurfCorr prep colon ∧ GLit ':' colon value ∧ ScannerSurfCorr after value ∧
      TImplicitKey first colon [] := by
  obtain ⟨gram,scan,content,whites,corr,read,gate⟩ := current.reading
  obtain ⟨colon,prepared⟩ := scanNextToken_preprocess_corr sc scan corr prep ':' walk
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeCorr : ScannerSurfCorr active colon := corr_of_allowDirectives_update prepared
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have activeKey : active.simpleKey = prep.simpleKey := by dsimp [active]; split <;> rfl
  have activeLine : active.line = prep.line := by dsimp [active]; split <;> rfl
  have peek : active.peek? = some ':' := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  obtain ⟨value,token,atValue⟩ := dispatchBlockValue_full_prod active colon activeCorr peek dispatch
  have identity : prep.simpleKey = sc.simpleKey :=
    L4YAML.Proofs.SavedFramePath.post_close_nonempty_identity rfl walk nonempty
  have fields := L4YAML.Proofs.ColFloor.scanValueClearKey_fields active
  have actualLine := L4YAML.Proofs.ColFloor.scanValueValidate_key_line
    (scanValue_validation_of_success (dispatchBlock_colon_scanValue dispatch))
    (fields.2.2.2.2.1.trans activeBlock) live
  have originalLine : (scanValueClearKey active).simpleKey.pos.line = sc.simpleKey.pos.line := by
    rw [L4YAML.Proofs.KeySnapshot.surviving_clear_identity active live,activeKey,identity]
  have same : sc.simpleKey.pos.line = prep.line := originalLine.symm.trans (actualLine.trans (fields.1.trans activeLine))
  have entire := read.trans ((preprocess_motion walk).line_read corr prepared)
  have unbroken : ¬ BreakBetween first colon := entire.no_break same
  have inline := content_inline_colon content whites corr gate walk prepared token unbroken
  have colonSuffix : colon.chars <:+ gram.chars := gopt_suffix (fun _ _ => sSeparateInLine_suffix) inline
  have converted := KeyConversion.trace_flowContent_toKey content (Or.inl ⟨rfl,rfl⟩)
  have keyContent : TFlowContent 0 .blockKey first gram [] := by
    rcases converted with key | residue
    · exact key
    · rcases residue with broken | eof
      · exact (unbroken (breakBetween_extend_right colonSuffix broken)).elim
      · have empty : colon.chars = [] := by
          unfold atEnd at eof
          rw [eof] at colonSuffix
          exact List.eq_nil_of_suffix_nil colonSuffix
        cases token
        cases empty
  exact ⟨colon,value,prepared,token,atValue,.jsonKey _ _ _ _ (.content _ _ _ _ _ keyContent) inline⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
