import KeySiteCoordinateReduction
import BlockOpeningFollower
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
namespace L4YAML.Tests.Guards.ImplicitValueGate
set_option maxHeartbeats 5000000

/-- A block value that resolves a live simple key stamps the original
line, directly in the real scanner. -/
lemma resolved_value_stamp {p q : ScannerState}
    (h : scanValue p = .ok q) (hf : p.inFlow = false)
    (hk : (scanValueClearKey p).simpleKey.possible = true) :
    q.implicitValueLine = some p.line := by
  unfold scanValue at h
  simp only [bind,Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Except.ok.injEq] at h; subst h
  change (if _ then _ else some p.line) = some p.line
  simp [hf,hk]

/-- Existing production refusal theorem, now directly composed with the
resolved-value stamp and actual preprocessing. A same-line block dispatch
cannot follow a resolved implicit value. -/
lemma resolved_value_no_next_block {p q r : ScannerState} {c : Char}
    (h : scanValue p = .ok q) (hf : p.inFlow = false)
    (hk : (scanValueClearKey p).simpleKey.possible = true)
    (hpre : scanNextToken_preprocess q = .ok (some (r,c)))
    (hr : r.line = p.line) (hrf : r.inFlow = false)
    (t : ScannerState) :
    scanNextToken_dispatchBlockIndicators r c ≠ .ok (some t) := by
  intro hd
  have hstamp := resolved_value_stamp h hf hk
  have hkeep := preprocess_preserves_implicitValueLine _ _ _ hpre
  have hbad := (dispatchBlock_ok_sameLine_false hd hrf).1
  rw [hkeep,hstamp,hr] at hbad
  simp at hbad

#print axioms resolved_value_stamp
#print axioms resolved_value_no_next_block

open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs

/-- An implicit-value line stamp remains live through arbitrarily nested
content/flow work on that line. The only nonstructural dispatch arm that
could write the register is a block colon, but the existing gate rules out
every block indicator on the stamped line. -/
lemma stamped_nonstructural_step {s p q : ScannerState} {c : Char}
    (h : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstruct : scanNextToken_dispatchStructural p c = .ok none)
    (hstamp : s.implicitValueLine = some p.line) :
    q.implicitValueLine = s.implicitValueLine := by
  obtain ⟨p',c',he,harms⟩ := step_arms h
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hkeep := preprocess_preserves_implicitValueLine _ _ _ hpre
  have had : (adOf p).implicitValueLine = s.implicitValueLine := by
    rw [adOf_ivl,hkeep]
  have hl : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · rw [hstruct] at hstr; cases hstr
  · exact (dispatchFlow_ivl hflow).trans had
  · by_cases hf : (adOf p).inFlow = true
    · exact (dispatchBlock_ivl_flow hblock hf).trans had
    · have hn : (adOf p).inFlow = false := by simpa using hf
      have hb := (dispatchBlock_ok_sameLine_false hblock hn).1
      rw [had,hstamp,hl] at hb
      simp at hb
  · exact (dispatchContent_implicitValueLine hcontent).trans had

#print axioms stamped_nonstructural_step

/-- A scanner path whose dispatches land on one physical source line and
do not cross a stream structural dispatch. This is scanner reachability,
not a claim that all token spans are such walks. -/
inductive OnLine (l : Nat) (start : ScannerState) : ScannerState → Prop where
  | refl : OnLine l start start
  | step {s p q : ScannerState} {c : Char} :
      OnLine l start s →
      scanNextToken s = .ok (some q) →
      scanNextToken_preprocess s = .ok (some (p,c)) →
      scanNextToken_dispatchStructural p c = .ok none →
      p.line = l →
      OnLine l start q

lemma stamp_on_line {l : Nat} {start endpoint : ScannerState}
    (h : OnLine l start endpoint) (hs : start.implicitValueLine = some l) :
    endpoint.implicitValueLine = some l := by
  induction h with
  | refl => exact hs
  | step _ h hc hstr hl ih =>
    rw [stamped_nonstructural_step h hc hstr (by rw [hl]; exact ih)]
    exact ih

lemma no_block_after_same_line_walk {p start endpoint ready : ScannerState} {c : Char}
    (hv : scanValue p = .ok start) (hf : p.inFlow = false)
    (hk : (scanValueClearKey p).simpleKey.possible = true)
    (h : OnLine p.line start endpoint)
    (hp : scanNextToken_preprocess endpoint = .ok (some (ready,c)))
    (hl : ready.line = p.line) (hr : ready.inFlow = false)
    (q : ScannerState) :
    scanNextToken_dispatchBlockIndicators ready c ≠ .ok (some q) := by
  intro hd
  have hs := stamp_on_line h (resolved_value_stamp hv hf hk)
  have he := preprocess_preserves_implicitValueLine _ _ _ hp
  have hbad := (dispatchBlock_ok_sameLine_false hd hr).1
  rw [he,hs,hl] at hbad
  simp at hbad

#print axioms stamp_on_line
#print axioms no_block_after_same_line_walk
end L4YAML.Tests.Guards.ImplicitValueGate
