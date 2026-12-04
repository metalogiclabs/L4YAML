module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import Research.FlowBlock.FrozenFlow
public section
namespace FlowBlockResearch
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowIndexLift StreamBridge.TPendingNode

lemma flow_open_step_named (sp_start : SurfPos) (sc s' : ScannerState) (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (hO : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → OpenFacts sp_start sc s_prep c) :
    ∃ base ev_pre, FlowInvAt sp_start base ev_pre s' ∧
      ∃ prep c, scanNextToken_preprocess sc = .ok (some (prep,c)) ∧ ScannerSurfCorr prep base ∧ goOut prep.tokens.toList [] = (ev_pre, []) := by
  have h_ok₀ := h_ok
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  split at h_ok
  · simp at h_ok
  · split at h_ok
    · exact absurd (Except.ok.inj h_ok) nofun
    · rename_i s_pre c_pre h_pre
      have hfl := preprocess_preserves_flowLevel sc s_pre c_pre h_pre
      have h_ad_fl : (if s_pre.allowDirectives then
          { s_pre with allowDirectives := false, documentEverStarted := true } else s_pre).flowLevel = 0 := by
        rw [← h0, ← hfl]; split <;> rfl
      split at h_ok
      · simp at h_ok
      rename_i u_dn h_dn
      cases u_dn
      split at h_ok
      · simp at h_ok
      rename_i u_fv h_fv
      cases u_fv
      generalize h_str_eq : scanNextToken_dispatchStructural s_pre c_pre = str_res at h_ok
      split at h_ok
      · simp at h_ok
      · split at h_ok
        · rename_i s_str
          have h := Except.ok.inj h_ok; injection h with h; subst h
          have := ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h_str_eq
          omega
        · split at h_ok
          · simp at h_ok
          · split at h_ok
            · simp at h_ok
            rename_i u_bare h_bare
            cases u_bare
            split at h_ok
            · simp at h_ok
            · split at h_ok
              · rename_i s_flow_out h_flow_disp
                have h := Except.ok.inj h_ok; injection h with h; subst h
                obtain ⟨sp_gram, sp_block, sp_base, sp_flow, sp_scan, sp_blockT, ev_c, ev_o, m, h_stream, h_stack,
                  h_flowK, h_pending, h_corr, b, h_closed, h_go, h_side⟩ := hO _ _ h_pre
                obtain ⟨g', bl', fl', sn', ev_g, q1, q2, arm, q4, _, q6, q7, q8⟩ :=
                  accum_step_flow_pairK sc sp_start sp_gram sp_block sp_flow sp_scan s_pre s_flow_out c_pre
                    h_stream h_stack h_flowK (fun _ => h_pending) h_corr (fun h => by omega) h_pre b.sound h_dn h_fv
                    h_bare b.base b.mono h_str_eq h_flow_disp
                have h_c : c_pre = '[' ∨ c_pre = '{' := by
                  cases arm with
                  | openBase bb _ _ _ _ _ h_c => subst h_c; cases bb <;> simp
                  | _ => omega
                have h_open : ∃ sb, ScannerSurfCorr s_pre sb ∧
                    TFlowStackK sp_start s_flow_out s_flow_out.flowLevel s_flow_out.flowStack
                      (tailOf s_flow_out.tokens) bl' sb fl' ([] ++ ev_g) := by
                  rcases q4 with ⟨_, sb, hsb, hK⟩ | ⟨h0', _⟩
                  · rcases hsb with ⟨hpos, _⟩ | ⟨_, _, hbr⟩
                    · omega
                    · exact ⟨sb, hbr, hK⟩
                  · omega
                obtain ⟨sb, hbr, hK⟩ := h_open
                have h_route : FlowRoute sp_start sb m (ev_c ++ ev_o) ∧ m ≤ minContentIndentOf s_flow_out := by
                  rcases h_side with ⟨park, h_floor, h_next, h_nur⟩ | ⟨rfl, h_col, h_bare_route⟩
                  · obtain ⟨sp_prep, hcorr_prep, h_sep_or⟩ :=
                      preprocess_some_separate_at_floor m sc sp_scan s_pre c_pre h_floor h_corr h_pre (GStar.nil _)
                        (fun _ _ => h_next.gate)
                    have h_sep_or := h_sep_or.imp_left (fun h => And.intro (resolve_eps_of_next h_next
                      h_corr hcorr_prep (preprocess_some_peek h_pre) h_c h.1) h.2)
                    rcases h_sep_or with ⟨h_sep, h_floor_prep⟩ | ⟨sp_mid, h_ssl, h_col, h_ur, _⟩
                    · have hsb : sb = sp_prep := ScannerSurfCorr_unique hbr hcorr_prep
                      subst hsb
                      refine ⟨flow_route_park park h_sep, ?_⟩
                      rw [minContentIndentOf_congr
                        ((L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents h_flow_disp).trans
                          (by split <;> rfl : (if s_pre.allowDirectives then
                              { s_pre with allowDirectives := false, documentEverStarted := true }
                            else s_pre).indents = s_pre.indents))]
                      exact h_floor_prep
                    · exact absurd h_ur (h_nur _ _ hcorr_prep h_ssl h_col)
                  · obtain ⟨sp_prep, h_sep, hcorr_prep⟩ :=
                      preprocess_some_separate_lines_0 sc sp_scan s_pre c_pre h_corr h_col h_pre
                    have hsb : sb = sp_prep := ScannerSurfCorr_unique hbr hcorr_prep
                    subst hsb
                    exact ⟨fun sp_tok evs hT sp_mid h_ssl => h_bare_route sp_mid evs
                      (.flowInBlock 0 .blockIn sp_scan sb sp_tok sp_mid evs h_sep (.content _ _ _ _ _ hT) h_ssl),
                      Nat.zero_le _⟩
                exact ⟨sb, ev_c ++ ev_o, ⟨g', bl', fl', sn', sp_blockT, ev_c, ev_o, [] ++ ev_g, m, q1, q2, hK, q6, q7 (by omega),
                  (q8 _ _).2 h0 h_go, b.step h_ok₀, h_closed, h_route.1, h_route.2, rfl⟩,
                  s_pre, c_pre, h_pre, hbr, h_go⟩
              · rename_i h_flow_none
                split at h_ok
                · simp at h_ok
                · split at h_ok
                  · rename_i s_blk h_blk
                    have h := Except.ok.inj h_ok; injection h with h; subst h
                    have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ h_blk
                    omega
                  · rename_i h_blk_none
                    split at h_ok
                    · simp at h_ok
                    · rename_i u_adj h_adj
                      cases u_adj
                      split at h_ok
                      · simp at h_ok
                      · rename_i s_cnt h_cnt
                        have h := Except.ok.inj h_ok; injection h with h; subst h
                        have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_cnt
                        omega

#print axioms flow_open_step_named
end FlowBlockResearch
