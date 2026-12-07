import L4YAML.Proofs.Production.StreamAccum
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Actual landed colon geometry. The no-break arm is excluded by the
scanner's physical line numbers, rather than a caller-supplied layout.
Feeds TraceOwner.colon_return / value_parent, then scan_content_gives_stream_v2. -/
lemma actual_colon_landing {before prep after : ScannerState} {gram scan colon : SurfPos}
    (corr : ScannerSurfCorr before scan) (trail : GStar SSWhite gram scan) (next : NextIsSep before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (prepared : ScannerSurfCorr prep colon) (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      ':' = .ok (some after))
    (unchecked : before.needIndentCheck = false) (real : L4YAML.Proofs.FlowAdjacency.LastTokenReal before.tokens)
    (crossed : prep.line ≠ before.line) :
    ∃ line, SSLComments gram line ∧ line.col = 0 ∧ SIndent colon.col line colon := by
  obtain ⟨line,ws,gap,split,white,_,atGap,stopped,suffix⟩ :=
    preprocess_some_ssl_comments_landing before scan prep ':' corr walk trail
      (fun _ _ => next.gate)
  have gapEq : gap = colon := ScannerSurfCorr_unique atGap prepared
  have wsEq : ws = colon := by
    rcases stopped with same | eof
    · exact same.symm.trans gapEq
    · rw [preprocess_some_peek walk] at eof; cases eof
  rw [wsEq] at white
  rcases split with landed | inline
  · have spaces : ∃ offset, SIndent offset line colon := by
      rcases gstar_white_sIndent_or_tab white with spaces | tab
      · exact spaces
      · exact (tab_refutes_dispatch block corr suffix landed.2.1 prepared white tab walk dispatch).elim
    obtain ⟨offset,indent⟩ := spaces
    have columns := L4YAML.Proofs.LandingTab.SIndent_col' indent
    have same : offset = colon.col := by omega
    exact ⟨line,landed.1,landed.2.1,same ▸ indent⟩
  · exact (crossed (inline.2.2.1 unchecked real).1).elim

#print axioms actual_colon_landing
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
