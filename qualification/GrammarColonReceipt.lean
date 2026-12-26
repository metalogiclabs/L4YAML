import GrammarTapeScalarFrontier
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StructureProduction
open L4YAML.Proofs.Serialization.TraceOf
namespace L4YAML.Tests.Guards.GrammarColonReceipt

lemma colon_native_receipt {s t : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr s q) (hpk : s.peek? = some ':')
    (hd : scanNextToken_dispatchBlockIndicators s ':' = .ok (some t)) :
    ∃ r, GLit ':' q r ∧ ScannerSurfCorr t r := by
  unfold scanNextToken_dispatchBlockIndicators at hd
  simp only [bind,Except.bind,pure,Except.pure] at hd
  simp at hd
  split at hd
  · rename_i hg
    split at hd
    · cases hd
    · rename_i u hu
      simp at hd
      subst t
      obtain ⟨r,hl,hr⟩ := scanValue_prod s q hc hpk u hu
      exact ⟨r,hl,hr⟩
  · cases hd

#print axioms colon_native_receipt
end L4YAML.Tests.Guards.GrammarColonReceipt
