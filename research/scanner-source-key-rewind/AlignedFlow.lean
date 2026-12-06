module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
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

/-- The existing current flow invariant with the original opening, route
    floor and pre-flow assurance prefix exposed as semantic parameters.
    Each is tied to current source grammar/event obligations; no old
    ScannerState or independent mirrored stack is retained. -/
def FlowAt (start base : SurfPos) (m : Nat) (prior : List Event) (sc : ScannerState) : Prop :=
  ∃ gram block flow scan blockT ec eo ev,
    SLYamlStream start gram ∧ BlockStack gram block ∧
    TFlowStackK start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) block base flow ev ∧
    ScannerSurfCorr sc scan ∧
    (InteriorGap sc (tailOf sc.tokens) flow scan ∧ LastTokenReal sc.tokens ∧ sc.allowDirectives = false) ∧
    FlowCoupled sc flow scan (ec ++ eo) ev [] ∧ ScanBundle sc ∧
    TLYamlStream start blockT ec ∧ FlowRoute start base m prior ∧ ec ++ eo = prior ∧
    m ≤ minContentIndentOf sc

/-- The actual outer-close content at its original opening, for every
    admitted current floor, with real after cursor and event equality.
    This output refers only to the current after state. -/
def ClosedFlowAt (base : SurfPos) (prior : List Event) (sc : ScannerState) : Prop :=
  ∃ ending events, ScannerSurfCorr sc ending ∧
    (∀ n, n ≤ minContentIndentOf sc → TFlowContent n .flowOut base ending events) ∧
    goOut sc.tokens.toList [] = (prior ++ events,[])

/-- Complete the retained key slot from the actual closed flow content.
    Separation is the original opening's grammar, and the admissible
    index is checked against the current scanner floor. -/
lemma ClosedFlowAt.key_completion {base slot : SurfPos} {prior : List Event}
    {sc : ScannerState} {n : Nat}
    (closed : ClosedFlowAt base prior sc)
    (separation : SSeparate (n+1) .flowOut slot base)
    (bound : n+1 ≤ minContentIndentOf sc) :
    ∃ ending events, ScannerSurfCorr sc ending ∧
      (∀ e, SSLComments ending e → TBlockIndented n .blockOut slot e events) ∧
      goOut sc.tokens.toList [] = (prior ++ events,[]) := by
  obtain ⟨ending,events,corr,content,coupling⟩ := closed
  exact ⟨ending,events,corr,(fun e comments =>
    .node n .blockOut slot e events (.flowInBlock (n+1) .blockOut slot base ending e events
      separation (.content _ _ _ _ _ (content _ bound)) comments)),coupling⟩

lemma FlowAt.to_inv {start base : SurfPos} {m : Nat} {prior : List Event} {sc : ScannerState}
    (source : FlowAt start base m prior sc) : FlowInv start sc := by
  obtain ⟨g,b,f,s,bt,ec,eo,ev,stream,stack,flow,corr,inside,coupling,bundle,closed,route,coupledPrefix,floor⟩ := source
  exact ⟨g,b,base,f,s,bt,ec,eo,ev,m,stream,stack,flow,corr,inside,coupling,bundle,closed,
    by simpa only [coupledPrefix] using route,floor⟩

lemma FlowAt.of_inv {start : SurfPos} {sc : ScannerState} (source : FlowInv start sc) :
    ∃ base m prior, FlowAt start base m prior sc := by
  obtain ⟨g,b,base,f,s,bt,ec,eo,ev,m,stream,stack,flow,corr,inside,coupling,bundle,closed,route,floor⟩ := source
  exact ⟨base,m,ec ++ eo,g,b,f,s,bt,ec,eo,ev,stream,stack,flow,corr,inside,coupling,bundle,closed,route,rfl,floor⟩

/-- The actual flow fold retains its exposed original source parameters
    and returns the closed content certificate before constructing Depth0. -/
lemma FlowAt.step {sp_start sp_base : SurfPos} {m : Nat} {prior : List Event}
    {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (hF : FlowAt sp_start sp_base m prior sc) :
    (1 ≤ s'.flowLevel → FlowAt sp_start sp_base m prior s') ∧
      (s'.flowLevel = 0 → Depth0 sp_start s' ∧ ClosedFlowAt sp_base prior s') := by
  obtain ⟨sp_gram, sp_block, sp_flow, sp_scan, sp_blockT, ev_c, ev_o, ev, h_stream, h_stack, h_flowK,
    h_corr, h_int, h_cpl, b, h_closed, h_route, prefixEq, h_m⟩ := hF
  have h_ok₀ := h_ok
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
                obtain ⟨g', bl', fl', sn', ev_g, q1, q2, _, q4, q5, q6, q7, q8⟩ :=
                  accum_step_flow_pairK sc sp_start sp_gram sp_block sp_flow sp_scan s_pre s_flow_out c_pre
                    h_stream h_stack h_flowK h_pending h_corr h_interior h_pre b.sound h_dn h_fv h_bare
                    b.base b.mono h_str_eq h_flow_disp
                rcases q4 with ⟨hpos', sb, hsb, hK⟩ | ⟨h0, hin, hK0, sp_tok, hct, hclose⟩
                · refine ⟨fun h1' => ?_, fun h0' => by omega⟩
                  rcases hsb with ⟨_, rfl⟩ | ⟨h0, _⟩
                  · exact ⟨g', bl', fl', sn', sp_blockT, ev_c, ev_o, ev ++ ev_g, q1, q2, hK, q6, q7 (by omega),
                      ((q8 _ _).1 (by omega) h_cpl).1 (by omega), hb', h_closed, h_route, prefixEq, h_m'⟩
                  · omega
                · refine ⟨fun h1' => by omega, fun _ => ?_⟩
                  have hgo := ((q8 (ev_c ++ ev_o) []).1 (by omega) h_cpl).2 h0
                  have frozenIndents : minContentIndentOf s_flow_out = minContentIndentOf sc :=
                    minContentIndentOf_congr (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow
                      sc s_flow_out (inFlow_of_flowLevel_eq hd) h_ok₀)
                  have closed : ClosedFlowAt sp_base prior s_flow_out :=
                    ⟨sp_tok,ev ++ ev_g,hct,
                      (fun n below => hclose n (by simpa only [frozenIndents] using below)),
                      by simpa only [prefixEq] using hgo⟩
                  refine ⟨⟨?_, ⟨false, g', bl', fl', sn', q1, hK0.1, q5 h0, nofun, q6, q2⟩, hb'⟩,closed⟩
                  exact ⟨false, sp_blockT, sp_tok, ev_c, ev_o ++ (ev ++ ev_g), [],
                    ⟨h_closed, by simpa [List.append_assoc] using hgo⟩,
                    .pendingContent sp_blockT sp_tok sp_tok ev_c _
                      (fun sp_mid h_ssl => by
                        simpa [List.append_assoc, ← prefixEq] using h_route sp_tok _ (hclose m h_m) sp_mid h_ssl)
                      (GStar.nil _) (flow_token h_flow_disp) (by
                        intro _
                        obtain ⟨sp_pre, hcpre⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr
                          sc sp_scan h_corr s_pre c_pre h_pre
                        have hpk : s_pre.peek? = some c_pre := preprocess_some_peek h_pre
                        have hpkad : (if s_pre.allowDirectives then
                            { s_pre with allowDirectives := false, documentEverStarted := true }
                          else s_pre).peek? = some c_pre := by split <;> exact hpk
                        exact flow_dispatch_gate (corr_of_allowDirectives_update hcpre) hpkad h_flow_disp), hct, nofun⟩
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
                    exact ⟨g', bl', fl', sn', sp_blockT, ev_c, ev_o, ev ++ ev_g, q1, q2, hK, q6, q7 (by omega),
                      key_step_coupled (by omega) b.akpi h_pre h_blk hHg h_cpl fl' sn', hb', h_closed, h_route, prefixEq, h_m'⟩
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
                        exact ⟨g', bl', fl', sn', sp_blockT, ev_c, ev_o, ev ++ ev_n, q1, q2, hK, q4, q5 (by omega),
                          q8 _ _ h_cpl, hb', h_closed, h_route, prefixEq, h_m'⟩


/-- Open from actual before facts at the real preprocessed source position
    and exact actual assurance prefix. The new invariant's source identity
    is produced by the dispatcher/correspondence, not chosen afterward. -/
lemma FlowAt.open_of_facts {sp_start base : SurfPos} {prior : List Event}
    {sc s' prep : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (walk : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (corr : ScannerSurfCorr prep base)
    (events : goOut prep.tokens.toList [] = (prior,[]))
    (facts : OpenFacts sp_start sc prep c) :
    ∃ m, FlowAt sp_start base m prior s' := by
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
                  h_flowK, h_pending, h_corr, b, h_closed, h_go, h_side⟩ :=
                    (by
                      have same : (prep,c) = (s_pre,c_pre) :=
                        Option.some.inj (Except.ok.inj (walk.symm.trans h_pre))
                      cases same
                      exact facts : OpenFacts sp_start sc s_pre c_pre)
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
                  rcases h_side with ⟨park, h_floor, h_next, h_guard⟩ | ⟨rfl, h_col, h_bare_route⟩ |
                    ⟨rfl, rfl, h_marker, h_land⟩
                  · obtain ⟨sp_prep, hcorr_prep, h_sep_or⟩ :=
                      preprocess_some_separate_at_floor m sc sp_scan s_pre c_pre h_floor h_corr h_pre (GStar.nil _)
                        (fun _ _ => h_next.gate)
                    have h_sep_or := h_sep_or.imp_left (fun h => And.intro (resolve_eps_of_next h_next
                      h_corr hcorr_prep (preprocess_some_peek h_pre) h_c h.1) h.2)
                    rcases h_sep_or with ⟨h_sep, h_floor_prep⟩ | ⟨sp_mid, h_ssl, h_col, h_ur, htabFacts, _, _⟩
                    · have hsb : sb = sp_prep := ScannerSurfCorr_unique hbr hcorr_prep
                      subst hsb
                      refine ⟨flow_route_park park h_sep, ?_⟩
                      rw [minContentIndentOf_congr
                        ((L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents h_flow_disp).trans
                          (by split <;> rfl : (if s_pre.allowDirectives then
                              { s_pre with allowDirectives := false, documentEverStarted := true }
                            else s_pre).indents = s_pre.indents))]
                      exact h_floor_prep
                    · rcases h_guard with h_nur | ⟨hright, hpos⟩
                      · exact absurd h_ur (h_nur _ _ hcorr_prep h_ssl h_col)
                      · rcases h_ur with ⟨j, sx, hj, hind, _, hend | htab⟩
                        · have hle := underRunEnd_col_le_currentIndent h_floor h_col hj hind hend hcorr_prep
                          omega
                        · rcases hpos with hp | hm
                          · exact (flowOpen_underRunTab_refuted h_floor htabFacts
                              (fun he => by rw [he] at h_col; omega) h_col hj hind htab h_c h_pre).elim
                          · omega
                  · obtain ⟨sp_prep, h_sep, hcorr_prep⟩ :=
                      preprocess_some_separate_lines_0 sc sp_scan s_pre c_pre h_corr h_col h_pre
                    have hsb : sb = sp_prep := ScannerSurfCorr_unique hbr hcorr_prep
                    subst hsb
                    exact ⟨fun sp_tok evs hT sp_mid h_ssl => h_bare_route sp_mid evs
                      (.flowInBlock 0 .blockIn sp_scan sb sp_tok sp_mid evs h_sep (.content _ _ _ _ _ hT) h_ssl),
                      Nat.zero_le _⟩
                  · obtain ⟨sp_land, h_ssl_m, h_sep⟩ := h_land sb hbr
                    exact ⟨fun sp_tok evs hT sp_mid h_ssl => by
                      simpa using TLYamlStream.suffixRoute h_closed h_marker h_ssl_m sp_mid evs
                        (.flowInBlock 0 .blockIn sp_land sb sp_tok sp_mid evs h_sep (.content _ _ _ _ _ hT) h_ssl),
                      Nat.zero_le _⟩
                have same : (prep,c) = (s_pre,c_pre) :=
                  Option.some.inj (Except.ok.inj (walk.symm.trans h_pre))
                have actualCorr : ScannerSurfCorr s_pre base := by cases same; exact corr
                have actualEvents : goOut s_pre.tokens.toList [] = (prior,[]) := by cases same; exact events
                have sameBase : sb = base := ScannerSurfCorr_unique hbr actualCorr
                have prefixEq : ev_c ++ ev_o = prior :=
                  (Prod.mk.inj (h_go.symm.trans actualEvents)).1
                exact ⟨m,g',bl',fl',sn',sp_blockT,ev_c,ev_o,[] ++ ev_g,q1,q2,
                  sameBase ▸ hK,q6,q7 (by omega),(q8 _ _).2 h0 h_go,b.step h_ok₀,h_closed,
                  by simpa only [sameBase,prefixEq] using h_route.1,prefixEq,h_route.2⟩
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

end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
end
