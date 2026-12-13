module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge

public section
open L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TokenEvents

/-- Exactly the scanner states visited from the seed, without a grammar assumption. -/
inductive Visited (input : String) : ScannerState → Prop where
  | seed : Visited input (scanSeed input)
  | step {sc t} : Visited input sc → scanNextToken sc = .ok (some t) → Visited input t

variable {input : String} {B BF : ScannerState → Prop}

lemma Visited.invariants {sc : ScannerState} (v : Visited input sc) (g : ScanTraceGap B BF input) :
    ScannerCorrectness.AllKeysValid sc ∧ DirectiveRuns.DirInv sc ∧
    (sc.flowLevel = 0 → Depth0 ⟨input.toList, 0⟩ sc ∧ B sc) ∧
    (1 ≤ sc.flowLevel → FlowInv ⟨input.toList, 0⟩ sc ∧ BF sc) := by
  induction v with
  | seed =>
    obtain ⟨h0, hd⟩ := scanSeed_depth0 input
    exact ⟨(scanSeed_dirInv input).1, (scanSeed_dirInv input).2, fun _ => ⟨hd, g.seed⟩,
      fun h => by omega⟩
  | @step sc s' _ h_some ih =>
    obtain ⟨hA, hI, h0, hF⟩ := ih
    refine ⟨ScannerCorrectness.scanNextToken_preserves_AllKeysValid sc s' hA h_some,
      DirectiveRuns.DirInv_scanNextToken sc s' hA hI h_some, fun h' => ?_, fun h' => ?_⟩
    · rcases Nat.eq_zero_or_pos sc.flowLevel with h_sc | h_sc
      · obtain ⟨h_d, h_B⟩ := h0 h_sc
        obtain ⟨h_t', h_B'⟩ := g.block sc s' h_some h_sc h' ⟨h_d, h_B⟩
        have h_t' : TDepth0 ⟨input.toList, 0⟩ s' := by
          by_cases hdir : ∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
              scanDirective s_prep ≠ .ok s'
          · by_cases hm : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ MarkerStep s_prep s'
            · by_cases hc : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
                  ContentStep s_prep s' c → ContentResidue ⟨input.toList, 0⟩ sc s_prep c
              · exact h_t' hdir hm hc
              · obtain ⟨s_prep, hc⟩ := Classical.not_forall.mp hc
                obtain ⟨c, hc⟩ := Classical.not_forall.mp hc
                obtain ⟨hp, hc⟩ := Classical.not_imp.mp hc
                obtain ⟨hcs, hc⟩ := Classical.not_imp.mp hc
                exact (content_of_depth0 h_d h_sc hp hcs).resolve_right hc
            · obtain ⟨s_prep, hm⟩ := Classical.not_forall.mp hm
              obtain ⟨c, hm⟩ := Classical.not_forall.mp hm
              obtain ⟨hp, hm⟩ := Classical.not_imp.mp hm
              exact marker_of_depth0 h_d hI h_sc hp (Classical.not_not.mp hm)
          · obtain ⟨s_prep, hdir⟩ := Classical.not_forall.mp hdir
            obtain ⟨hp, hdir⟩ := Classical.not_imp.mp hdir
            obtain ⟨hc, hdir⟩ := Classical.not_imp.mp hdir
            exact directive_of_depth0 h_d h_sc hp hc (Classical.not_not.mp hdir)
        exact ⟨⟨h_t', h_d.2.1.step h_some h_sc h' h_d.2.2, h_d.2.2.step h_some⟩, h_B'⟩
      · have h_d := (flow_fold_step _ sc s' h_some h_sc (hF h_sc).1).2 h'
        exact ⟨h_d, g.flowClose sc s' h_some h_sc h' h_d (hF h_sc).2⟩
    · rcases Nat.eq_zero_or_pos sc.flowLevel with h_sc | h_sc
      · obtain ⟨h_fin, h_bf⟩ := g.flowOpen sc s' h_some h_sc h' (h0 h_sc)
        exact ⟨(flow_open_of_depth0 h_some h_sc h' (h0 h_sc).1 (open_step_bracket h_some h_sc h').2).elim id
            (·.elim (absurd · (open_no_residue hI h_some h_sc h')) h_fin), h_bf⟩
      · exact ⟨(flow_fold_step _ sc s' h_some h_sc (hF h_sc).1).1 h',
          g.flowStep sc s' h_some h_sc h' (hF h_sc).2⟩


/-- There is no loss in fixing both predicates to scanner reachability. -/
lemma canonical_gap :
    (∃ B BF, ScanTraceGap B BF input) ↔ ScanTraceGap (Visited input) (Visited input) input := by
  constructor
  · rintro ⟨B, BF, g⟩
    exact {
      seed := .seed
      block := fun _ _ step _ zero h =>
        ⟨fun _ _ _ => (((h.2.step step).invariants g).2.2.1 zero).1.1, h.2.step step⟩
      flowOpen := fun _ _ step _ pos h =>
        ⟨fun _ => (((h.2.step step).invariants g).2.2.2 pos).1, h.2.step step⟩
      flowStep := fun _ _ step _ _ v => v.step step
      flowClose := fun _ _ step _ _ _ v => v.step step }
  · exact fun g => ⟨_, _, g⟩

/-- Only transitions *out of block context* can be first failures. -/
lemma gap_iff_block_exits :
    (∃ B BF, ScanTraceGap B BF input) ↔
      ∀ sc t, Visited input sc → sc.flowLevel = 0 → scanNextToken sc = .ok (some t) →
        (t.flowLevel = 0 → TDepth0 ⟨input.toList, 0⟩ t) ∧
        (1 ≤ t.flowLevel → FlowInv ⟨input.toList, 0⟩ t) := by
  rw [canonical_gap]
  constructor
  · intro g sc t v _ step
    have h := ((v.step step).invariants g).2.2
    exact ⟨fun hz => (h.1 hz).1.1, fun hp => (h.2 hp).1⟩
  · intro exits
    exact {
      seed := .seed
      block := fun sc t step zero z h =>
        ⟨fun _ _ _ => (exits sc t h.2 zero step).1 z, h.2.step step⟩
      flowOpen := fun sc t step zero p h =>
        ⟨fun _ => (exits sc t h.2 zero step).2 p, h.2.step step⟩
      flowStep := fun _ _ step _ _ v => v.step step
      flowClose := fun _ _ step _ _ _ v => v.step step }

end
end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
