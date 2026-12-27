import GrammarTapeDirective
import GrammarTapeBlockScalar
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarTapeEof
open L4YAML.Tests.Guards.GrammarTapeNext
open L4YAML.Tests.Guards.GrammarTapeFrontier
open L4YAML.Tests.Guards.GrammarTapeGuardedFrontier
open L4YAML.Tests.Guards.GrammarTapeBracketCut
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeCoreFrontier

/-- All the original scanner's successful structural, flow, quote and property
dispatch families are covered. The remaining core consists of block indicators
and plain or block-scalar content, not the previous 34 unrelated error leaves. -/
def BlockTransport : Prop := ∀ i s p t c, Member i → ScanPrefix i s →
    TapeCut i s → scanNextToken_preprocess s = .ok (some (p,c)) →
    scanNextToken s = .ok (some t) → BlockGate p c → IndicatorStep p t c → TapeCut i t

def ScalarTransport : Prop := ∀ i s p t c, Member i → ScanPrefix i s →
    TapeCut i s → scanNextToken_preprocess s = .ok (some (p,c)) →
    scanNextToken s = .ok (some t) → BlockGate p c →
    scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none →
    ContentStep p t c → c ≠ '"' → c ≠ '\'' → c ≠ '&' → c ≠ '*' → c ≠ '!' → TapeCut i t

lemma flow_dispatch_chars {p t : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some t)) : IsBracket c ∨ c = ',' := by
  by_cases h1 : c = '['
  · exact .inl (.inl h1)
  by_cases h2 : c = ']'
  · exact .inl (.inr (.inl h2))
  by_cases h3 : c = '{'
  · exact .inl (.inr (.inr (.inl h3)))
  by_cases h4 : c = '}'
  · exact .inl (.inr (.inr (.inr h4)))
  by_cases h5 : c = ','
  · exact .inr h5
  have h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp [bind,Except.bind,pure,Except.pure,h1,h2,h3,h4,h5] at h

theorem guarded_from_core (B : BlockTransport) (S : ScalarTransport) : GuardedRemainingTransport := by
  intro i s p t c hm path ht hp hn hb hd hs ha hx htag hcomma hmark
  obtain ⟨pp,c',hpp,hstep⟩ := step_kind hn
  rw [hp] at hpp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpp))
  rcases hstep with ⟨rfl,_,_,hdir⟩ | hmk | ⟨_,hflow⟩ | ⟨hg,hi⟩ | ⟨hg,hnone,hcontent⟩
  · exact L4YAML.Tests.Guards.GrammarTapeDirective.tape_cut_directive_step path ht hp hn hdir
  · exact (hmark hmk).elim
  · exact (flow_dispatch_chars hflow).elim (fun h => (hb h).elim) (fun h => (hcomma h).elim)
  · exact B i s p t c hm path ht hp hn hg hi
  · exact S i s p t c hm path ht hp hn hg hnone hcontent hd hs ha hx htag

theorem leaf33_core_frontier (B : BlockTransport) (S : ScalarTransport) :
    L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  leaf33_guarded_frontier (guarded_from_core B S)

#print axioms leaf33_core_frontier
end L4YAML.Tests.Guards.GrammarTapeCoreFrontier
