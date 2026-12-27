import GrammarTapeQuote
import GrammarTapeAnchor
import GrammarTapeAlias
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarTapeEof
open L4YAML.Tests.Guards.GrammarTapeBracketCut
open L4YAML.Tests.Guards.GrammarTapeNext
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeFrontier

def RemainingTransport : Prop := ∀ i s p t c, Member i → ScanPrefix i s →
    TapeCut i s → scanNextToken_preprocess s = .ok (some (p,c)) →
    scanNextToken s = .ok (some t) →
    ¬ IsBracket c → c ≠ '"' → c ≠ '&' → c ≠ '*' → TapeCut i t

theorem neutral_from_remaining (H : RemainingTransport) : NeutralTransport := by
  intro i s p t c hm path ht hp hn hb
  by_cases hq : c = '"'
  · subst c
    exact L4YAML.Tests.Guards.GrammarTapeQuote.tape_cut_double_step path ht hp hn
  by_cases ha : c = '&'
  · subst c
    exact L4YAML.Tests.Guards.GrammarTapeAnchor.tape_cut_anchor_step path ht hp hn
  by_cases hx : c = '*'
  · subst c
    exact L4YAML.Tests.Guards.GrammarTapeAlias.tape_cut_alias_step path ht hp hn
  exact H i s p t c hm path ht hp hn hb hq ha hx

lemma qualified_transport (H : RemainingTransport) {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) : TapeCut i s :=
  tape_cut_prefix (neutral_from_remaining H) hm path

theorem leaf33_from_remaining (H : RemainingTransport) :
    L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  leaf33_from_neutral_transport (neutral_from_remaining H)

#print axioms leaf33_from_remaining
end L4YAML.Tests.Guards.GrammarTapeFrontier
