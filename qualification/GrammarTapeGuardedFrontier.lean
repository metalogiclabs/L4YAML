import GrammarTapeFrontier
import GrammarTapeSingle
import GrammarTapeTag
import GrammarTapeComma
import GrammarTapeMarker
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarTapeEof
open L4YAML.Tests.Guards.GrammarTapeBracketCut
open L4YAML.Tests.Guards.GrammarTapeNext
open L4YAML.Tests.Guards.GrammarTapeFrontier
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeGuardedFrontier

/-- Only the non-bracket, non-quoted, non-property, non-comma,
non-marker successful transitions remain. -/
def GuardedRemainingTransport : Prop := ∀ i s p t c, Member i → ScanPrefix i s →
    TapeCut i s → scanNextToken_preprocess s = .ok (some (p,c)) →
    scanNextToken s = .ok (some t) →
    ¬ IsBracket c → c ≠ '"' → c ≠ '\'' → c ≠ '&' → c ≠ '*' → c ≠ '!' → c ≠ ',' →
    ¬ MarkerStep p t → TapeCut i t

theorem remaining_from_guarded (H : GuardedRemainingTransport) : RemainingTransport := by
  intro i s p t c hm path ht hp hn hb hd ha hx
  by_cases hsq : c = '\''
  · subst c
    exact L4YAML.Tests.Guards.GrammarTapeSingle.tape_cut_single_step path ht hp hn
  by_cases htag : c = '!'
  · subst c
    exact L4YAML.Tests.Guards.GrammarTapeTag.tape_cut_tag_step path ht hp hn
  by_cases hcomma : c = ','
  · subst c
    exact L4YAML.Tests.Guards.GrammarTapeComma.tape_cut_comma_step path ht hp hn
  by_cases hmark : MarkerStep p t
  · exact L4YAML.Tests.Guards.GrammarTapeMarker.marker_tape hm.1 path hn hp hmark
  exact H i s p t c hm path ht hp hn hb hd hsq ha hx htag hcomma hmark

theorem leaf33_guarded_frontier (H : GuardedRemainingTransport) :
    L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  leaf33_from_remaining (remaining_from_guarded H)

#print axioms leaf33_guarded_frontier
end L4YAML.Tests.Guards.GrammarTapeGuardedFrontier
