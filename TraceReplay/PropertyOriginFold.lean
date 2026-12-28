import PropertyRouteCarrier
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.TraceIndicatorRoute L4YAML.Tests.Guards.PropertyRouteCarrier L4YAML.Tests.Guards.PropertySeqAtRoute
namespace L4YAML.Tests.Guards.PropertyOriginFold

/-- Only scanner facts characterize the origin. Frame evidence is not part of
this recognizer; it is kept separately by the fold from the birth step. -/
inductive PropertyOrigin (input : String) : ScannerState → Prop where
  | first {s p t c} : ScanPrefix input s → s.flowLevel = 0 →
      0 < s.col → 0 ≤ s.currentIndent →
      (∃ u, s.tokens.back? = some u ∧ (u.val = .value ∨ u.val = .key)) →
      scanNextToken_preprocess s = .ok (some (p,c)) → scanNextToken s = .ok (some t) →
      ContentStep p t c → (c = '&' ∨ c = '!') → p.currentIndent < (p.col : Int) →
      PropertyOrigin input t
  | more {s p t c} : PropertyOrigin input s → ScanPrefix input s → s.flowLevel = 0 → 0 < s.col →
      scanNextToken_preprocess s = .ok (some (p,c)) → scanNextToken s = .ok (some t) →
      ContentStep p t c → ((c = '!' ∧ AnchorLast s) ∨ (c = '&' ∧ TagLast s)) →
      ¬ PropFull s → p.currentIndent < (p.col : Int) → PropertyOrigin input t

/-- No ghost state: this is a proposition about the same current scanner state
and the actual pending route. -/
def OriginCertificate (input : String) (s : ScannerState) : Prop :=
  PropertyOrigin input s → PropOutPark ⟨input.toList,0⟩ s

lemma origin_seed (input : String) : OriginCertificate input (scanSeed input) := by
  intro h
  cases h with
  | first p _ _ _ _ _ h => exact (p.seed_no_pred h).elim
  | more _ p _ _ _ h => exact (p.seed_no_pred h).elim

/-- Actual invariant transition: only the immediate predecessor is needed.
The original frames at the birth step are enough to furnish the route. -/
lemma origin_step {input : String} {s t : ScannerState} (path : ScanPrefix input s)
    (T : TFrames0 ⟨input.toList,0⟩ s) (C : OriginCertificate input s)
    (hok : scanNextToken s = .ok (some t)) : OriginCertificate input t := by
  intro h
  cases h with
  | first p h0 hcol htop hlast hp h hc hcr hr =>
    obtain rfl := p.pred_unique path h hok
    exact propOutPark_birth (outPark_of_frames_value T htop hlast) h0 hcol hp h hc hcr hr
  | more prev p h0 hcol hp h hc hother hn hr =>
    obtain rfl := p.pred_unique path h hok
    exact propOutPark_more (C prev) h0 hcol hp h hc hother hn hr

lemma origin_after_flow {input : String} {s t : ScannerState} (path : ScanPrefix input s)
    (h1 : 1 ≤ s.flowLevel) (hok : scanNextToken s = .ok (some t)) : OriginCertificate input t := by
  intro h
  cases h with
  | first p h0 _ _ _ _ h =>
    obtain rfl := p.pred_unique path h hok
    omega
  | more _ p h0 _ _ h =>
    obtain rfl := p.pred_unique path h hok
    omega


#print axioms origin_seed
#print axioms origin_step
#print axioms origin_after_flow
end L4YAML.Tests.Guards.PropertyOriginFold
