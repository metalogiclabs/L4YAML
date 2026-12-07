module
public import AlignedFlow
public import RunReceipt
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.StructureProduction L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk
open L4YAML.Proofs.ScannerPlainScalarValid L4YAML.Proofs.FlowIndexLift TPendingNode

/-- Actual inside-flow syntax and event coupling at the original opening.
    No outer semantic route or closed T stream is required. The current
    scanner supplies the stack, floor, cursor and events; no mirror stack
    or future syntax witness is stored. -/
def FlowMotion (start base : SurfPos) (prior : List Event) (sc : ScannerState) : Prop :=
  ∃ gram block flow scan events,
    SLYamlStream start gram ∧ BlockStack gram block ∧
    TFlowStackK start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) block base flow events ∧
    ScannerSurfCorr sc scan ∧
    (InteriorGap sc (tailOf sc.tokens) flow scan ∧ LastTokenReal sc.tokens ∧ sc.allowDirectives = false) ∧
    FlowCoupled sc flow scan prior events [] ∧ ScanBundle sc

lemma FlowAt.motion {start base : SurfPos} {prior : List Event} {m : Nat} {sc : ScannerState}
    (aligned : FlowAt start base m prior sc) : FlowMotion start base prior sc := by
  obtain ⟨g,b,f,s,bt,ec,eo,ev,stream,stack,flow,corr,inside,coupling,bundle,closed,route,prefixEq,floor⟩ := aligned
  exact ⟨g,b,f,s,ev,stream,stack,flow,corr,inside,by simpa only [prefixEq] using coupling,bundle⟩

lemma FlowMotion.step {sp_start sp_base : SurfPos} {prior : List Event}
    {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (hF : FlowMotion sp_start sp_base prior sc) :
    (1 ≤ s'.flowLevel → FlowMotion sp_start sp_base prior s') ∧
      (s'.flowLevel = 0 → SDepth0 sp_start s' ∧ ClosedFlowAt sp_base prior s') := by
  obtain ⟨sp_gram,sp_block,sp_flow,sp_scan,ev,h_stream,h_stack,h_flowK,h_corr,h_int,h_cpl,b⟩ := hF
  have h_ok₀ := h_ok
  have hb' : ScanBundle s' := b.step h_ok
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
                obtain ⟨g', bl', fl', sn', ev_g, q1, q2, _, q4, q5, q6, q7, q8⟩ :=
                  accum_step_flow_pairK sc sp_start sp_gram sp_block sp_flow sp_scan s_pre s_flow_out c_pre
                    h_stream h_stack h_flowK h_pending h_corr h_interior h_pre b.sound h_dn h_fv h_bare
                    b.base b.mono h_str_eq h_flow_disp
                rcases q4 with ⟨hpos', sb, hsb, hK⟩ | ⟨h0, hin, hK0, sp_tok, hct, hclose⟩
                · refine ⟨fun h1' => ?_, fun h0' => by omega⟩
                  rcases hsb with ⟨_, rfl⟩ | ⟨h0, _⟩
                  · exact ⟨g', bl', fl', sn', ev ++ ev_g, q1, q2, hK, q6, q7 (by omega),
                      ((q8 _ _).1 (by omega) h_cpl).1 (by omega), hb'⟩
                  · omega
                · refine ⟨fun h1' => by omega, fun _ => ?_⟩
                  have hgo := ((q8 prior []).1 (by omega) h_cpl).2 h0
                  have frozenIndents : minContentIndentOf s_flow_out = minContentIndentOf sc :=
                    minContentIndentOf_congr (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow
                      sc s_flow_out (inFlow_of_flowLevel_eq hd) h_ok₀)
                  have closed : ClosedFlowAt sp_base prior s_flow_out :=
                    ⟨sp_tok,ev ++ ev_g,hct,
                      (fun n below => hclose n (by simpa only [frozenIndents] using below)),
                      hgo⟩
                  exact ⟨⟨false,g',bl',fl',sn',q1,hK0.1,q5 h0,nofun,q6,q2⟩,closed⟩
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
                    exact ⟨g', bl', fl', sn', ev ++ ev_g, q1, q2, hK, q6, q7 (by omega),
                      key_step_coupled (by omega) b.akpi h_pre h_blk hHg h_cpl fl' sn', hb'⟩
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
                        exact ⟨g', bl', fl', sn', ev ++ ev_n, q1, q2, hK, q4, q5 (by omega),
                          q8 _ _ h_cpl, hb'⟩



end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
end
