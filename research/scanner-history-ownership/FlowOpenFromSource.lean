module
public import AlignedFlow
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

/-- Consume a route produced by an original context/history, while the
    real scanner transition produces the new flow syntax and event coupling.
    No after FlowInv/FlowAt, OpenFacts or universal under-run exclusion is
    assumed. The numerical after floor is a scanner projection. -/
lemma FlowAt.open_from_route {sp_start base sp_blockT : SurfPos} {prior ev_c ev_o : List Event}
    {m : Nat} {sc s' prep : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (walk : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (corr : ScannerSurfCorr prep base)
    (events : goOut prep.tokens.toList [] = (prior,[]))
    (surface : SDepth0 sp_start sc) (clear : sc.directivesPresent = false)
    (b : ScanBundle sc) (h_closed : TLYamlStream sp_start sp_blockT ev_c)
    (prefixEq : ev_c ++ ev_o = prior)
    (route : FlowRoute sp_start base m prior) (floor : m ≤ minContentIndentOf s') :
    FlowAt sp_start base m prior s' := by
  obtain ⟨flag,sp_gram,sp_block,sp_flow,sp_scan,h_stream,h_flow,h_pending,h_dir,h_corr,h_stack⟩ := surface
  have flagFalse : flag = false := by
    cases flag with
    | false => rfl
    | true => have := h_dir rfl; simp [clear] at this
  subst flag
  have h_flowK := tflowStackK_of_depth0 h0 h_flow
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
                have same : (prep,c) = (s_pre,c_pre) :=
                  Option.some.inj (Except.ok.inj (walk.symm.trans h_pre))
                have actualCorr : ScannerSurfCorr s_pre base := by cases same; exact corr
                have actualEvents : goOut s_pre.tokens.toList [] = (prior,[]) := by cases same; exact events
                have sameBase : sb = base := ScannerSurfCorr_unique hbr actualCorr
                have h_go : goOut s_pre.tokens.toList [] = (ev_c ++ ev_o,[]) := by
                  simpa only [prefixEq] using actualEvents
                exact ⟨g',bl',fl',sn',sp_blockT,ev_c,ev_o,[] ++ ev_g,q1,q2,
                  sameBase ▸ hK,q6,q7 (by omega),(q8 _ _).2 h0 h_go,b.step h_ok₀,h_closed,
                  route,prefixEq,floor⟩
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
