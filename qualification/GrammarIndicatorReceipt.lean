import GrammarTapeCoreFrontier
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StructureProduction
open L4YAML.Proofs.Serialization.TraceOf
namespace L4YAML.Tests.Guards.GrammarIndicatorReceipt

lemma dash_native_receipt {s t : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr s q) (hpk : s.peek? = some '-')
    (hd : scanNextToken_dispatchBlockIndicators s '-' = .ok (some t)) :
    ∃ r, GLit '-' q r ∧ ScannerSurfCorr t r ∧ q.chars[1]?.all isBlankBool = true := by
  unfold scanNextToken_dispatchBlockIndicators at hd
  simp only [bind,Except.bind,pure,Except.pure] at hd
  simp at hd
  split at hd
  · rename_i hg
    have hblank : isBlockEntryCandidate s = true := hg.2
    split at hd
    · cases hd
    · rename_i u hu
      simp at hd
      subst t
      obtain ⟨r,hl,hr⟩ := scanBlockEntry_prod s q hc hpk u hu
      refine ⟨r,hl,hr,?_⟩
      unfold isBlockEntryCandidate at hblank
      rw [peekAt_of_corr hc 1] at hblank
      cases hq : q.chars[1]? <;> simp_all
  · cases hd

lemma question_native_receipt {s t : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr s q) (hpk : s.peek? = some '?')
    (hd : scanNextToken_dispatchBlockIndicators s '?' = .ok (some t)) :
    ∃ r, GLit '?' q r ∧ ScannerSurfCorr t r ∧ q.chars[1]?.all isBlankBool = true := by
  unfold scanNextToken_dispatchBlockIndicators at hd
  simp only [bind,Except.bind,pure,Except.pure] at hd
  simp at hd
  split at hd
  · rename_i hg
    have hkey := hg.1.1
    have hfollower := hg.2
    have hblank : q.chars[1]?.all isBlankBool = true := by
      unfold isKeyCandidate at hkey
      unfold flowKeyFollowerOk at hfollower
      rw [peekAt_of_corr hc 1] at hkey hfollower
      cases hq : q.chars[1]? <;> cases hflow : s.inFlow <;> simp_all
    split at hd
    · cases hd
    · rename_i u hu
      simp at hd
      subst t
      obtain ⟨r,hl,hr⟩ := scanKey_prod s q hc hpk u hu
      exact ⟨r,hl,hr,hblank⟩
  · cases hd

#print axioms dash_native_receipt
#print axioms question_native_receipt
end L4YAML.Tests.Guards.GrammarIndicatorReceipt
