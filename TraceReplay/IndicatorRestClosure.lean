import PropertyDoubleOrigin
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.TraceIndicatorRoute L4YAML.Tests.Guards.IndicatorKindClosure
open L4YAML.Tests.Guards.PropertyOriginFold L4YAML.Tests.Guards.PropertyDoubleOrigin
open L4YAML.Tests.Guards.PropertyRouteCarrier
namespace IndicatorRestClosure

/-- The original residue has exactly one possible form, not an empty type.
The actual scanner must be opening a same-indent sequence behind a property. -/
lemma owed_iff {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?') (hn : ¬ NodeLast s) :
    IndicatorOwed ⟨input.toList,0⟩ s p c ↔
      (p.col : Int) ≤ p.currentIndent ∧ SeqAt s p c ∧ PropLast s := by
  constructor
  · rintro (⟨_,h⟩ | ⟨hle,hbad | hstay | ⟨hseq,hres⟩⟩)
    · exact (right_indicator_residue_refuted B hp hi hc hn h).elim
    · exact (left_missing_kind_refuted B hp hi hc hle hbad).elim
    · exact (left_indicator_no_stay B.2.2.1 B.2.1 hp hi
        (hc.elim Or.inl (fun h => .inr (.inl h))) hle hstay.2).elim
    · have h := hseq.1
      subst c
      exact ⟨hle,hseq,seqAtResidue_only_prop B hp hi hle hn hres⟩
  · rintro ⟨hle,hseq,hpl⟩
    exact .inr ⟨hle,.inr (.inr ⟨hseq,.inr (.inl hpl)⟩)⟩

/-- Correct replacement for the refutation-only side: produce the actual next
frame state on every owed indicator step using the retained origin route. -/
lemma produce {input : String} {s p t : ScannerState} {c : Char}
    (C : OriginCertificate input s) (B : BaseStep input s t)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?') (hn : ¬ NodeLast s)
    (ho : IndicatorOwed ⟨input.toList,0⟩ s p c) : TFrames0 ⟨input.toList,0⟩ t := by
  obtain ⟨hle,hseq,hpl⟩ := (owed_iff B hp hi hc hn).mp ho
  have h := hseq.1
  subst c
  have O := property_origin_complete B hp hi hseq hpl
  obtain ⟨_,hkeep,ks,htop⟩ := hseq
  obtain ⟨sp,hcorr⟩ := corr_of_prefix B.2.2.1
  exact (propOutPark_seqAt (C O) B.2.2.1 B.2.1 hp hi hle hkeep htop).back
    (docFree_back hcorr B.1 hp (hi.not_boundary hp))

#print axioms owed_iff
#print axioms produce
end IndicatorRestClosure
