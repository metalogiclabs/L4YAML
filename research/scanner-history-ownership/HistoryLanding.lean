module
public import MapHistoryAdvance
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessProduction

lemma whites_ending_at_zero {a b : SurfPos} (white : GStar SSWhite a b) (zero : b.col = 0) : a = b := by
  cases white with
  | nil => rfl
  | cons _ middle _ first rest =>
    have bound := gstar_sswhite_col_ge middle b rest
    cases first <;> simp only at bound <;> omega

/-- A real preprocess landing at column zero produces the comments that
    complete the previous entry. Whitespace and no-break alternatives are
    resolved from the landing's actual column. -/
lemma comments_of_preprocess_to_zero {sc prep : ScannerState} {c : Char} {position landing : SurfPos}
    (corr : ScannerSurfCorr sc position)
    (step : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (next : NextIsSep sc) (atLanding : ScannerSurfCorr prep landing) (zero : landing.col = 0) :
    SSLComments position landing := by
  obtain ⟨mid,ws,actual,cases,white,_,atActual,ending,_⟩ :=
    preprocess_some_ssl_comments_landing sc position prep c corr step (GStar.nil _) (fun _ _ => next.gate)
  have sameActual : actual = landing := ScannerSurfCorr_unique atActual atLanding
  subst actual
  have same : landing = ws := ending.resolve_right (by rw [preprocess_some_peek step]; simp)
  subst ws
  have midEq : mid = landing := whites_ending_at_zero white zero
  subst mid
  rcases cases with ⟨comments,_,_⟩ | ⟨same,nonzero,_⟩
  · exact comments
  · subst position
    exact (nonzero zero).elim
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
