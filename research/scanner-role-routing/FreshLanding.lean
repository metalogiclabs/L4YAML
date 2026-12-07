import FreshEmptyRoute
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- A genuinely NEW empty-key reservation after a completed flow value
    forces the landed arm. The real colon's tab check produces SIndent;
    neither comments nor indentation are supplied by the caller. -/
lemma fresh_colon_landing {closed prep after : ScannerState} {ending colon : SurfPos}
    (corr : ScannerSurfCorr closed ending)
    (walk : scanNextToken_preprocess closed = .ok (some (prep,':')))
    (prepared : ScannerSurfCorr prep colon) (notComment : ¬ CommentOk closed)
    (nic : closed.needIndentCheck = false) (allowed : closed.simpleKeyAllowed = false)
    (earlier : closed.simpleKey.pos.offset < closed.offset)
    (fresh : prep.simpleKey.pos = prep.currentPos) (block : prep.inFlow = false)
    (clear : prep.allowDirectives = false)
    (dispatch : scanNextToken_dispatchBlockIndicators prep ':' = .ok (some after)) :
    ∃ line, SSLComments ending line ∧ SIndent prep.col line colon := by
  obtain ⟨line,ws,actual,cases,white,_,actualCorr,finish,suffix⟩ :=
    preprocess_some_ssl_comments_landing closed ending prep ':' corr walk
      (GStar.nil _) (fun _ _ h => notComment h.1)
  have same := ScannerSurfCorr_unique actualCorr prepared
  subst actual
  have atWs : colon = ws := finish.resolve_right (by rw [preprocess_some_peek walk]; simp)
  subst ws
  rcases cases with landed | inline
  · obtain ⟨comments,zero,_⟩ := landed
    rcases gstar_white_sIndent_or_tab white with ⟨n,indent⟩ | tab
    · have column := SIndent_col indent
      have size : n = prep.col := by have := prepared.col_eq; omega
      subst n
      exact ⟨line,comments,indent⟩
    · have raw : scanNextToken_dispatchBlockIndicators
          (if prep.allowDirectives then
            {prep with allowDirectives := false,documentEverStarted := true} else prep)
          ':' = .ok (some after) := by simpa only [clear,Bool.false_eq_true,↓reduceIte] using dispatch
      exact (tab_refutes_dispatch block corr suffix zero prepared white tab walk raw).elim
  · obtain ⟨_,_,_,_,unchanged⟩ := inline
    have sameKey := (unchanged nic allowed).1
    have keyOffset : prep.simpleKey.pos.offset = closed.simpleKey.pos.offset :=
      congrArg (fun k : SimpleKeyState => k.pos.offset) sameKey
    have newOffset : prep.simpleKey.pos.offset = prep.offset := congrArg YamlPos.offset fresh
    have progressed := preprocess_offset_ge closed prep ':' walk
    omega

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
