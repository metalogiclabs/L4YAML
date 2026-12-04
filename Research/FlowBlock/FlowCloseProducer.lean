/- Research-only copy of the owner flow fold with the actual close evidence
   surfaced. No claim that the residue is already excluded at every colon. -/
module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import Research.FlowBlock.TraceKeyLift
public meta import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import all L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public section
namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowIndexLift TPendingNode
open L4YAML.Proofs.FlowKeyLift

@[expose] def FlowCloseKeyEvidence (sc : ScannerState) : Prop :=
  ∃ n base stop events, ScannerSurfCorr sc stop ∧
    TFlowContent n .flowOut base stop events ∧
      (TImplicitKey base stop events ∨ SepResidue base stop)

/-- **The fold's one step inside a flow collection.**  Staying inside keeps `FlowInv`; the base
`]` / `}` lands on `TDepth0` through the route, the finished node parked as content. -/
lemma flow_fold_step_expose_key (sp_start : SurfPos) (sc s' : ScannerState) (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (hF : FlowInv sp_start sc) :
    (1 ≤ s'.flowLevel → FlowInv sp_start s') ∧
      (s'.flowLevel = 0 → TDepth0 sp_start s' ∧ ScanBundle s' ∧ FlowCloseKeyEvidence s') := by
  obtain ⟨sp_gram, sp_block, sp_base, sp_flow, sp_scan, sp_blockT, ev_c, ev_o, ev, m, h_stream, h_stack, h_flowK,
    h_corr, h_int, h_cpl, b, h_closed, h_route, h_m⟩ := hF
  have hb' : ScanBundle s' := b.step h_ok
  have h_m' : m ≤ minContentIndentOf s' := by
    rw [minContentIndentOf_congr (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow sc s'
      (inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)) h_ok)]
    exact h_m
  have h_pending : sc.flowLevel = 0 → PendingNode sc false sp_start sp_flow sp_scan := fun h => by omega
  have h_interior : sc.flowLevel ≥ 1 → InteriorGap sc (tailOf sc.tokens) sp_flow sp_scan ∧
      LastTokenReal sc.tokens ∧ sc.allowDirectives = false := fun _ => h_int
  obtain ⟨d, hd⟩ : ∃ d, sc.flowLevel = d + 1 := ⟨sc.flowLevel - 1, by omega⟩
  unfold scanNextToken at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  split at h_ok
  · simp at h_ok
  · split at h_ok
    · exact absurd (Except.ok.inj h_ok) nofun
    · rename_i s_pre c_pre h_pre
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
          have hfl := preprocess_preserves_flowLevel sc s_pre c_pre h_pre
          exact absurd h_str_eq (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
            s_pre s_str c_pre (inFlow_of_flowLevel_eq (hfl.trans hd))
            ((L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc s_pre c_pre h_pre).trans h_int.2.2))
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
                obtain ⟨g', bl', fl', sn', ev_g, q1, q2, _, q4, _, q6, q7, q8⟩ :=
                  accum_step_flow_pairK sc sp_start sp_gram sp_block sp_flow sp_scan s_pre s_flow_out c_pre
                    h_stream h_stack h_flowK h_pending h_corr h_interior h_pre b.sound h_dn h_fv h_bare
                    b.base b.mono h_str_eq h_flow_disp
                rcases q4 with ⟨hpos', sb, hsb, hK⟩ | ⟨h0, hin, hK0, sp_tok, hct, hclose⟩
                · refine ⟨fun h1' => ?_, fun h0' => by omega⟩
                  rcases hsb with ⟨_, rfl⟩ | ⟨h0, _⟩
                  · exact ⟨g', bl', sb, fl', sn', sp_blockT, ev_c, ev_o, ev ++ ev_g, m, q1, q2, hK, q6, q7 (by omega),
                      ((q8 _ _).1 (by omega) h_cpl).1 (by omega), hb', h_closed, h_route, h_m'⟩
                  · omega
                · refine ⟨fun h1' => by omega, fun _ => ⟨?_, hb', ?_⟩⟩
                  · have hgo := ((q8 (ev_c ++ ev_o) []).1 (by omega) h_cpl).2 h0
                    exact ⟨false, sp_blockT, sp_tok, ev_c, ev_o ++ (ev ++ ev_g), [],
                      ⟨h_closed, by simpa [List.append_assoc] using hgo⟩,
                      .pendingContent sp_blockT sp_tok sp_tok ev_c _
                        (fun sp_mid h_ssl => by
                          simpa [List.append_assoc] using h_route sp_tok _ (hclose m h_m) sp_mid h_ssl)
                        (GStar.nil _), hct, nofun⟩
                  · exact ⟨m, sp_base, sp_tok, ev ++ ev_g, hct, hclose m h_m,
                      FlowTraceKeyResearch.flowContent_key_or_residue (hclose m h_m)⟩
              · rename_i h_flow_none
                split at h_ok
                · simp at h_ok
                · split at h_ok
                  · rename_i s_blk h_blk
                    have h := Except.ok.inj h_ok; injection h with h; subst h
                    obtain ⟨g', bl', fl', sn', ev_g, q1, q2, _, hK, _, q6, q7, hHg⟩ :=
                      accum_step_key_pairK sc sp_start sp_gram sp_block sp_flow sp_scan s_pre s_blk c_pre
                        h_stream b.kbc b.scf h_stack h_flowK h_pending h_corr h_interior h_pre h_dn h_fv
                        h_str_eq h_blk h_bare b.base b.mono b.sound b.cf b.lkt (by omega)
                    have hfl' : s_blk.flowLevel = sc.flowLevel :=
                      (ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ h_blk).trans
                        ((show (if s_pre.allowDirectives then { s_pre with allowDirectives := false, documentEverStarted := true } else s_pre).flowLevel = s_pre.flowLevel by split <;> rfl).trans (preprocess_preserves_flowLevel sc s_pre c_pre h_pre))
                    refine ⟨fun h1' => ?_, fun h0' => by omega⟩
                    exact ⟨g', bl', sp_base, fl', sn', sp_blockT, ev_c, ev_o, ev ++ ev_g, m, q1, q2, hK, q6, q7 (by omega),
                      key_step_coupled (by omega) b.akpi h_pre h_blk hHg h_cpl fl' sn', hb', h_closed, h_route, h_m'⟩
                  · rename_i h_blk_none
                    split at h_ok
                    · simp at h_ok
                    · rename_i u_adj h_adj
                      cases u_adj
                      split at h_ok
                      · simp at h_ok
                      · rename_i s_cnt h_cnt
                        have h := Except.ok.inj h_ok; injection h with h; subst h
                        have h_not_doc : (if s_pre.allowDirectives then
                              { s_pre with allowDirectives := false, documentEverStarted := true }
                            else s_pre).col = 0 →
                          atDocumentBoundary (if s_pre.allowDirectives then
                              { s_pre with allowDirectives := false, documentEverStarted := true }
                            else s_pre) = false := by
                          split
                          · intro hcol
                            have : atDocumentBoundary
                              { s_pre with allowDirectives := false, documentEverStarted := true }
                              = atDocumentBoundary s_pre := by
                              unfold atDocumentBoundary atDocumentStart atDocumentEnd
                                ScannerState.peekAt?; rfl
                            rw [this]
                            exact dispatchStructural_none_not_doc_boundary h_str_eq hcol
                          · exact dispatchStructural_none_not_doc_boundary h_str_eq
                        obtain ⟨g', bl', fl', sn', ev_n, q1, q2, _, q4, q5, hbl, hK, q8⟩ :=
                          accum_step_content_pairK sc sp_start sp_gram sp_block sp_flow sp_scan s_pre s_cnt c_pre
                            h_stream h_stack h_flowK h_pending h_corr h_interior h_pre b.sound h_dn h_fv
                            h_flow_none h_blk_none h_adj h_bare b.base b.mono h_cnt h_str_eq h_not_doc hd
                        subst hbl
                        have hfl' : s_cnt.flowLevel = sc.flowLevel :=
                          (ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_cnt).trans
                            ((show (if s_pre.allowDirectives then { s_pre with allowDirectives := false, documentEverStarted := true } else s_pre).flowLevel = s_pre.flowLevel by split <;> rfl).trans (preprocess_preserves_flowLevel sc s_pre c_pre h_pre))
                        refine ⟨fun h1' => ?_, fun h0' => by omega⟩
                        exact ⟨g', bl', sp_base, fl', sn', sp_blockT, ev_c, ev_o, ev ++ ev_n, m, q1, q2, hK, q4, q5 (by omega),
                          q8 _ _ h_cpl, hb', h_closed, h_route, h_m'⟩

#print axioms flow_fold_step_expose_key
end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
