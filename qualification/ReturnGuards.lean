import ReturnInduction
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.ReturnInduction
open L4YAML.Tests.Guards.Section77Residual
namespace L4YAML.Tests.Guards.ReturnGuards

/- Determine which remaining leaves can actually be emitted at the end
   of a zero-depth member. Constructor 13 was paid in the base census. -/
lemma end_support {i : String} {s : ScannerState} {e : ScanError}
    (hm : Member i) (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hn : scanNextToken s=.ok none) (he : EndError s e) :
    e.ctorIdx=22 ∨ e.ctorIdx=36 := by
  have h13 := scansAt_13 i e (site_implies_refusal ⟨s,path,.inr ⟨hn,he⟩⟩)
  rcases he with ⟨hf,_⟩ | ⟨_,_,rfl⟩ | ⟨_,_,hd⟩ | ⟨_,_,_,hv⟩
  · omega
  · exact (h13 rfl hm).elim
  · unfold scanLoop_checkDanglingNode at hd
    split at hd
    · cases hd; exact .inr rfl
    · cases hd
  · unfold scanLoop_checkFlowValueIndent at hv
    split at hv
    · cases hv; exact .inl rfl
    · cases hv

def StepAt (k : Nat) : Prop :=
  ∀ i, Member i → ∀ s (e : ScanError), ScanPrefix i s → Active i s → e.ctorIdx=k →
    scanNextToken s ≠ .error e

def EndAt (k : Nat) : Prop :=
  ∀ i, Member i → ∀ s (e : ScanError), ScanPrefix i s → s.flowLevel=0 → e.ctorIdx=k →
    scanNextToken s=.ok none → ¬ EndError s e

def Checks : Prop :=
  (∀ k, k ∈ remainingScans → k ≠ 33 → StepAt k) ∧ EndAt 22 ∧ EndAt 36

lemma checks_needed (h : Remaining) : Checks := by
  have hs := all_leaves_iff_local.mp (scanner_iff_all_scans.mp (scanner_iff_remaining.mpr h))
  exact ⟨fun _ _ _ i hm s e path _ _ => hs.1 i hm s e path,
    fun i hm s e path _ _ => hs.2 i hm s e path,
    fun i hm s e path _ _ => hs.2 i hm s e path⟩

lemma checks_suffice (h : Stable) (hc : Checks) : Remaining := by
  apply ReturnInduction.remaining h
  intro k hk h33 i hm s e path ha he
  refine ⟨hc.1 k hk h33 i hm s e path ha he,?_⟩
  intro hz hn herr
  rcases end_support hm path hz hn herr with h22|h36
  · exact hc.2.1 i hm s e path hz h22 hn herr
  · exact hc.2.2 i hm s e path hz h36 hn herr

lemma scanner_iff_checks (h : Stable) : ScannerComplete ↔ Checks :=
  scanner_iff_remaining.trans ⟨checks_needed, checks_suffice h⟩

#print axioms end_support
#print axioms checks_needed
#print axioms scanner_iff_checks
end L4YAML.Tests.Guards.ReturnGuards
