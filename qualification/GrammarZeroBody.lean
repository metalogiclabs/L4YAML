import GrammarAtomicCut
import GrammarBlockSuccessfulPart
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarAtomicCut
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil L4YAML.Tests.Guards.GrammarSuccessAnchorUntil
open L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarZeroBody

def StructuralResidual : Prop :=
  ∀ i s p t c b e z, Member i → ScanPrefix i s → BodyActive i s b e z → s.flowLevel=0 →
    scanNextToken_preprocess s=.ok (some (p,c)) →
    scanNextToken_dispatchStructural p c=.ok (some t) →
    scanNextToken s=.ok (some t) → OwnedUntil i t e

/-- Only successful block scalar and block plain dispatch remain after
all other actual content families have been independently transported. -/
def ScalarResidual : Prop :=
  ∀ i s p t c b e z, Member i → ScanPrefix i s → BodyActive i s b e z → s.flowLevel=0 →
    scanNextToken_preprocess s=.ok (some (p,c)) →
    ¬ QuoteChar c → c≠'&' → c≠'*' → c≠'!' →
    scanNextToken_dispatchContent (adOf p) c=.ok t →
    scanNextToken s=.ok (some t) → OwnedUntil i t e

theorem zero_body_from_residuals (Hstruct : StructuralResidual) (Hscalar : ScalarResidual) : ZeroBodyPreservation := by
  intro i s t b e z hm path ha hz hs
  cases recipe_of_success hs with
  | structural hp _ hr => exact Hstruct i _ _ _ _ b e z hm path ha hz hp hr hs
  | flow hp hg hstr hcontent hf =>
    rename_i p c
    have hzero := hz
    have hlev : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp]; exact hzero
    have hchar := flow_dispatch_bracket hf hlev
    have hchar' : FlowChar c := by rcases hchar with rfl|rfl <;> simp [FlowChar]
    exact preserve_block_flow_open path ha.cut ha.before hp hg hstr hcontent hchar' hs
  | indicator hp hg hstr hcg hfl hi =>
    rename_i p c
    have hhash : c ≠ '#' := by intro h; subst c; exact no_success_hash hp hs
    exact preserve_owned_block_indicator path hz ha.cut ha.before hp hhash hi hs
  | content hp hg hstr hcg hfl hbl hadj hc =>
    rename_i p c
    by_cases hq : QuoteChar c
    · exact preserve_owned_quote path ha.cut ha.before hp hq hs
    by_cases ha' : c='&'
    · subst c; exact preserve_owned_anchor path ha.cut ha.before hp hs
    by_cases hal : c='*'
    · subst c; exact preserve_owned_alias path ha.cut ha.before hp hs
    by_cases htag : c='!'
    · subst c; exact preserve_owned_tag path ha.cut ha.before hp hs
    exact Hscalar i _ _ _ _ b e z hm path ha hz hp hq ha' hal htag hc hs

theorem leaf33_from_structural_and_scalar (Hstruct : StructuralResidual) (Hscalar : ScalarResidual) :
    L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  leaf33_from_zero_body (zero_body_from_residuals Hstruct Hscalar)

#print axioms leaf33_from_structural_and_scalar
end L4YAML.Tests.Guards.GrammarZeroBody
