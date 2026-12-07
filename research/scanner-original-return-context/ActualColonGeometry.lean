import CompletedTraceOrigins
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.TabIndentBridge
open L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
/-- Actual later-line colon preprocessing produces its comments and exact
    spaces. All guards concern current scanner fields/tokens, not syntax. -/
lemma actual_landed_colon_layout {before prep after : ScannerState} {gram scan : SurfPos}
    (corr : ScannerSurfCorr before scan) (whites : GStar SSWhite gram scan)
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (walk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      ':' = .ok (some after)) :
    ∃ line colon, SSLComments gram line ∧ SIndent prep.col line colon ∧ ScannerSurfCorr prep colon ∧
      prep.simpleKey.possible = true ∧ prep.simpleKey.pos.col = prep.col := by
  obtain ⟨line,ws,colon,split,white,_,prepared,ending,suffix⟩ :=
    preprocess_some_ssl_comments_landing before scan prep ':' corr walk whites (fun _ _ => next.gate)
  have same : colon = ws := ending.resolve_right (by rw [preprocess_some_peek walk]; simp)
  rw [← same] at white
  have landed : SSLComments gram line ∧ line.col = 0 ∧ prep.simpleKey.possible = true ∧ prep.simpleKey.pos.col = prep.col := by
    rcases split with landed | inline
    · have saved := landed.2.2 (by rw [corr.col_eq]; exact nonzero) block
      exact ⟨landed.1,landed.2.1,saved.1,saved.2.1⟩
    · have equalLine := (inline.2.2.1 nic real).1
      omega
  rcases gstar_white_sIndent_or_tab white with ⟨offset,indent⟩ | tab
  · have columns := L4YAML.Proofs.LandingTab.SIndent_col' indent
    have actual := prepared.col_eq
    have width : offset = prep.col := by omega
    exact ⟨line,colon,landed.1,width ▸ indent,prepared,landed.2.2⟩
  · exact (tab_refutes_dispatch block corr suffix landed.2.1 prepared white tab walk dispatch).elim
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
