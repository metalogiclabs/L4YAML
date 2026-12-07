import SeqOpening
import SameRowPhase
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.TabIndentBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The REAL dash walk and its successful tab guard produce spaces,
    inline or landed. No whitespace grammar is a premise. No whole-input
    acceptance is required. Successful dispatch alone is not a push. -/
lemma actual_sequence_continuation_layout {before prep after : ScannerState} {gram scan dash : SurfPos}
    (corr : ScannerSurfCorr before scan) (whites : GStar SSWhite gram scan)
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : L4YAML.Proofs.FlowAdjacency.LastTokenReal before.tokens) (later : before.line < prep.line)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
    (prepared : ScannerSurfCorr prep dash) (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '-' = .ok (some after)) :
    ∃ line, SSLComments gram line ∧ line.col = 0 ∧ SIndent dash.col line dash := by
  obtain ⟨line,ws,gap,split,white,_,atGap,stopped,suffix⟩ :=
    preprocess_some_ssl_comments_landing before scan prep '-' corr walk whites
      (fun _ _ => next.gate)
  have gapEq : gap = dash := ScannerSurfCorr_unique atGap prepared
  have wsEq : ws = dash := by
    rcases stopped with same | eof
    · exact same.symm.trans gapEq
    · rw [preprocess_some_peek walk] at eof; cases eof
  rw [wsEq] at white
  have spaces : ∃ offset, SIndent offset line dash := by
    rcases gstar_white_sIndent_or_tab white with spaces | tab
    · exact spaces
    · exfalso
      let active := if prep.allowDirectives then
        {prep with allowDirectives := false,documentEverStarted := true} else prep
      have activeCorr : ScannerSurfCorr active dash := corr_of_allowDirectives_update prepared
      have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
      have input : active.input = before.input := by
        have eq := preprocess_input walk
        dsimp [active]; split <;> exact eq
      have located : line.chars <:+ active.input.toList := by
        rw [input]; exact suffix.trans (corr_chars_suffix corr)
      exact scanBlockEntry_tab_ne activeBlock (tabRun_scan_of_located activeCorr located tab)
        (dispatchBlockIndicators_dash_scan dispatch).2
  obtain ⟨offset,indent⟩ := spaces
  rcases split with landed | inline
  · have width := L4YAML.Proofs.LandingTab.SIndent_col' indent
    have same : offset = dash.col := by omega
    exact ⟨line,landed.1,landed.2.1,same ▸ indent⟩
  · have sameLine := (inline.2.2.1 nic real).1
    omega


end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
