import GrammarTapeDash
import GrammarTapeQuestion
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarTapeCoreFrontier
open L4YAML.Tests.Guards.GrammarTapeEof
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeScalarFrontier

def ColonTransport : Prop := ∀ i s p t, Member i → ScanPrefix i s →
    TapeCut i s → scanNextToken_preprocess s = .ok (some (p,':')) →
    scanNextToken s = .ok (some t) → BlockGate p ':' → IndicatorStep p t ':' → TapeCut i t

theorem block_from_colon (H : ColonTransport) : BlockTransport := by
  intro i s p t c hm path ht hp hn hg hi
  rcases IndicatorStep.char hi with rfl | rfl | rfl
  · exact L4YAML.Tests.Guards.GrammarTapeDash.tape_cut_dash_step path ht hp hn hi.2
  · exact L4YAML.Tests.Guards.GrammarTapeQuestion.tape_cut_question_step path ht hp hn hi.2
  · exact H i s p t hm path ht hp hn hg hi

theorem leaf33_scalar_frontier (C : ColonTransport) (S : ScalarTransport) :
    L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  leaf33_core_frontier (block_from_colon C) S

#print axioms leaf33_scalar_frontier
end L4YAML.Tests.Guards.GrammarTapeScalarFrontier
