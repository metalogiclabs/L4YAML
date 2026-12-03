import DocumentBoundaryCore
import L4YAML.Proofs.Serialization.TraceOf.Converse

/-! Run only on the patched tree. These statements mention upstream's live
TraceOf and ScanTraceGap, not a shadow grammar. -/
namespace DocumentBoundary.Patched
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

lemma asStrict {s t ev} (h : TLYamlStream s t ev) : StrictStream s t ev := by
  induction h with
  | single _ _ _ _ _ _ pre doc tail => exact .single pre doc tail
  | suffixContinue _ _ _ _ _ _ _ _ _ _ _ suffix pre doc tail ih =>
    exact .suffixContinue ih suffix pre doc tail
  | implicitContinue _ _ _ _ _ _ _ _ _ pre doc tail ih => exact .implicitContinue ih pre doc tail

lemma noTrace (ev : List Event) : ¬ TraceOf twoLines ev :=
  fun ⟨col,h⟩ => rejectsEveryDerivation ev ⟨col,asStrict h⟩

lemma negativeEvidence : ¬ ∃ ev, TraceOf "&a\n*a" ev := fun ⟨_, h⟩ => noTrace _ h
#print axioms negativeEvidence
end DocumentBoundary.Patched
