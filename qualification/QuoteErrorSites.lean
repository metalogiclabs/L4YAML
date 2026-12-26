import GrammarOwnedQuoteUntil
import QuoteEscapeNative
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarOwnedUntil L4YAML.Tests.Guards.GrammarOwnedQuoteUntil
open L4YAML.Tests.Guards.QuoteEscapeNative
namespace L4YAML.Tests.Guards.QuoteErrorSites
/-- The entire four original leaves share a single actual document selection
obligation. This is a reduction, not a proof of that obligation. -/
def QuoteCut : Prop := ∀ i s p, Member i → ScanPrefix i s →
    scanNextToken_preprocess s = .ok (some (p, '"')) →
    ∃ z, OwnedUntil i s z ∧ skipSep (surf i s) ≠ skipSep z

theorem four_from_quote_cut (h : QuoteCut) : ∀ k, 3 ≤ k → k ≤ 6 → ScansAt k := by
  intro k hk1 hk2 i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : RaisedBut false e := by
    rcases hsite with hx | ⟨_,hend⟩
    · apply (step_ok (tc:=false) s (fun p hp => ?_)).ok e hx
      obtain ⟨z,ht,hbefore⟩ := h i s p hm path hp
      refine ⟨fun er her => ?_⟩
      obtain ⟨_,h3,h4,h5,h6,_⟩ := owned_double_sites path ht hbefore hp her
      exact raised_of_four_not ⟨h3,h4,h5,h6⟩
    · exact four_end hend
  obtain ⟨h3,h4,h5,h6⟩ := four_not hsafe
  omega

#print axioms step_ok
#print axioms four_from_quote_cut
end L4YAML.Tests.Guards.QuoteErrorSites
