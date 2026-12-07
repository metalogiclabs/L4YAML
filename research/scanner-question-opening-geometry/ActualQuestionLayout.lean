import PairedQuestionSources
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.TabIndentBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The REAL question walk and its successful tab guard produce spaces,
    inline or landed. No whitespace grammar is a premise. No whole-input
    acceptance is required. Successful dispatch alone is not a push. -/
lemma actual_question_layout {before prep after : ScannerState} {slot question : SurfPos}
    (corr : ScannerSurfCorr before slot) (next : NextIsSep before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'?')))
    (prepared : ScannerSurfCorr prep question) (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after)) :
    (∃ offset, SIndent offset slot question) ∨
      ∃ line, SSLComments slot line ∧ line.col = 0 ∧ SIndent question.col line question := by
  obtain ⟨line,ws,gap,split,white,_,atGap,stopped,suffix⟩ :=
    preprocess_some_ssl_comments_landing before slot prep '?' corr walk (GStar.nil _)
      (fun _ _ => next.gate)
  have gapEq : gap = question := ScannerSurfCorr_unique atGap prepared
  have wsEq : ws = question := by
    rcases stopped with same | eof
    · exact same.symm.trans gapEq
    · rw [preprocess_some_peek walk] at eof; cases eof
  rw [wsEq] at white
  have spaces : ∃ offset, SIndent offset line question := by
    rcases gstar_white_sIndent_or_tab white with spaces | tab
    · exact spaces
    · exfalso
      let active := if prep.allowDirectives then
        {prep with allowDirectives := false,documentEverStarted := true} else prep
      have activeCorr : ScannerSurfCorr active question := corr_of_allowDirectives_update prepared
      have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
      have input : active.input = before.input := by
        have eq := preprocess_input walk
        dsimp [active]; split <;> exact eq
      have located : line.chars <:+ active.input.toList := by
        rw [input]; exact suffix.trans (corr_chars_suffix corr)
      exact scanKey_tab_ne activeBlock (tabRun_scan_of_located activeCorr located tab)
        (dispatchBlock_question_scanKey dispatch)
  obtain ⟨offset,indent⟩ := spaces
  rcases split with landed | inline
  · have width := L4YAML.Proofs.LandingTab.SIndent_col' indent
    have same : offset = question.col := by omega
    exact .inr ⟨line,landed.1,landed.2.1,same ▸ indent⟩
  · rw [inline.1] at indent
    exact .inl ⟨offset,indent⟩

/-- A real current parent/child geometry consumes the layout just
    produced by scanner execution, yielding the typed opening. These are
    source coordinates and current row projections, not a second stack. -/
lemma MapOpening.of_actual_question_layout {before prep after : ScannerState}
    {slot question : SurfPos} {parent child : Fin after.indents.size}
    (corr : ScannerSurfCorr before slot) (next : NextIsSep before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'?')))
    (prepared : ScannerSurfCorr prep question) (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (slotColumn : slot.col = width after parent+1)
    (childColumn : width after child = question.col)
    (proper : width after parent < width after child) : MapOpening after parent child slot question := by
  rcases actual_question_layout corr next walk prepared block dispatch with compact | landed
  · obtain ⟨offset,indent⟩ := compact
    have columns := L4YAML.Proofs.LandingTab.SIndent_col' indent
    exact .compact (by omega) indent
  · obtain ⟨line,comments,_,indent⟩ := landed
    exact .landed (by omega) comments (childColumn.symm ▸ indent)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
