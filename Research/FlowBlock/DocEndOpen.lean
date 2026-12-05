/- Research only. The document-end side is distinct from ordinary parked nodes.
   Supply its actual [79] landing, reject same-line opening, and transport
   events on the closed document's base indentation stack.
   The existing T-side closed trace and the actual preceding marker dispatch
   are explicit inputs. This does not prove universal B or retire an R2 site. -/
module
public import Research.FlowBlock.BlockCarrier
public import Research.FlowBlock.OpenOrigin
import all Research.FlowBlock.ProofPacket
import all L4YAML.Proofs.Production.StreamAccum
import all L4YAML.Proofs.Production.StructureProduction
public meta import Research.FlowBlock.ProofPacket
public meta import L4YAML.Scanner.Scanner
public meta import L4YAML.Proofs.Serialization.TokenEvents
public section

namespace FlowBlockResearch.DocEndOpen
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.FlowWalk L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.FlowIndexLift StreamBridge.TPendingNode

/-- The opening consumes an already derived zero-floor route at the real
    preprocessed cursor, without pretending the original park was at col 0. -/
@[expose] def ZeroRouteOpenFacts (start : SurfPos) (sc prep : ScannerState) (c : Char) : Prop :=
  ∃ gram block base flow scan tblock ec eo,
    SLYamlStream start gram ∧ BlockStack gram block ∧
    TFlowStackK start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) block base flow [] ∧
    PendingNode sc false start flow scan ∧ ScannerSurfCorr sc scan ∧ ScanBundle sc ∧
    TLYamlStream start tblock ec ∧
    goOut prep.tokens.toList [] = (ec ++ eo, []) ∧
    ((c = '[' ∨ c = '{') → ∃ land, ScannerSurfCorr prep land ∧
      FlowRoute start land 0 (ec ++ eo))

/-- Existing depth-zero stack conversion, named from the owner's P160 example. -/
lemma emptyTraceStack {start block flow : SurfPos} {sc : ScannerState}
    (h0 : sc.flowLevel = 0)
    (h : FlowStackK start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) block flow) :
    TFlowStackK start sc sc.flowLevel sc.flowStack (tailOf sc.tokens) block block flow [] := by
  refine ⟨h, ?_⟩
  obtain ⟨n, kc, km, g, s0, hB, hsz, _⟩ := h
  have hks : sc.flowStack = #[] := Array.eq_empty_of_size_eq_zero (by omega)
  rw [h0, hks] at hB ⊢
  generalize tailOf sc.tokens = tl at hB ⊢
  cases hB with
  | nil sp tl => exact ⟨#[], 0, KmSound.empty sc 0, fun n _ => ⟨.nil _ _, by omega⟩⟩
  | «open» d ks km tl sp_block sp_cur h => cases h

/-- At a closed document, the base stack cannot unwind another block.
    Saving placeholders changes neither events nor pending directives. -/
lemma preprocess_base_events {sc prep : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (bundle : ScanBundle sc) (hneg : sc.currentIndent < 0) (p : List String) :
    goOut prep.tokens.toList p = goOut sc.tokens.toList p := by
  have hs := size_le_one_of_currentIndent_neg bundle.base bundle.mono hneg
  have hi := preprocess_indents_of_size_le_one hs hpre
  rcases preprocess_tokens_of_indents_eq hpre hi with he | ⟨t,ht,he⟩
  · rw [he]
  · have hsilent : ∀ r, goOut [t] r = ([], r) := fun r => by
      rw [goOut_silent t (by rw [ht]; rfl) (by rw [ht]; simp)
        (by intro a b; rw [ht]; simp)]
      rfl
    rw [he, Array.toList_push, Array.toList_push, goOut_append,
      goOut_append, hsilent, hsilent]
    simp

section Marker
open L4YAML.Proofs.StructureProduction L4YAML.Proofs.StructureCoupling
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.PreprocessProduction L4YAML.Proofs.LandingTab
open L4YAML.Proofs.ScanStrictCoupling

/-- The actual landing, not a supplied separation or an assumed no-break
    property. The same-line arm is excluded by [204]'s suffix restriction. -/
lemma route_of_preprocess {start tblock scan : SurfPos} {sc prep : ScannerState}
    {ec : List Event} {c : Char}
    (stream : TLYamlStream start tblock ec) (marker : SCDocumentEnd tblock scan)
    (corr : ScannerSurfCorr sc scan) (next : NextIsSep sc)
    (tail : LineTailSuffix scan.chars)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c)))
    (hc : c = '[' ∨ c = '{') :
    ∃ land, ScannerSurfCorr prep land ∧ FlowRoute start land 0 (ec ++ [.endDocument]) := by
  obtain ⟨mid, ws, land, hland, hws, hcomment, hcorr, hpk, _⟩ :=
    preprocess_some_ssl_comments_landing sc scan prep c corr hpre
      (sp_gram := scan) (GStar.nil _) (fun _ _ => next.gate)
  have he : land = ws := by
    rcases hpk with h | h
    · exact h
    · rw [preprocess_some_peek hpre] at h
      cases h
  subst land
  rcases hland with h | h
  · have hsep : SSeparateLines 0 mid ws :=
      SSeparateLines.commented 0 mid mid ws (sslComments_refl_of_col0 h.2.1)
        (SFlowLinePrefix.mk 0 mid mid ws (SIndent.zero mid)
          (ScalarProduction.gstar_sswhite_to_gopt_sep hws))
    refine ⟨ws, hcorr, ?_⟩
    intro tok events hT finish hssl
    simpa [List.append_assoc] using
      TLYamlStream.suffixRoute stream marker h.1 finish events
        (.flowInBlock 0 .blockIn mid ws tok finish events hsep (.content _ _ _ _ _ hT) hssl)
  · rw [h.1] at hws
    obtain ⟨rest, hpos⟩ := ScalarProduction.peek_some_sp hcorr (preprocess_some_peek hpre)
    have hhead : ws.chars.head? = some c := by rw [hpos]; rfl
    exact (LineNoOpen.no_open_across_whites tail.toLineNoOpen hws hhead hc).elim

/-- Derive the three source-side facts from the actual preceding marker
    dispatcher, with no finite corpus assumptions. -/
lemma marker_payment {before sc : ScannerState} {tblock scan : SurfPos}
    (beforeCorr : ScannerSurfCorr before tblock)
    (atMarker : atDocumentEnd before = true)
    (hmark : scanDocumentEnd before = .ok sc)
    (beforeBase : IndentStackBase.SentinelBase before)
    (marker : SCDocumentEnd tblock scan) (corr : ScannerSurfCorr sc scan) :
    NextIsSep sc ∧ LineTailSuffix scan.chars ∧ sc.currentIndent < 0 := by
  obtain ⟨rest,hchars,_⟩ := atDocumentEnd_chars before tblock beforeCorr atMarker
  exact ⟨nextIsSep_after_marker3 beforeCorr hchars corr
      (SCDocumentEnd_chars marker hchars) (atDocumentEnd_follower atMarker),
    (scanDocumentEnd_restTailSuffix corr.end_eq hmark).to_surface corr,
    ColFloor.scanDocumentEnd_currentIndent_neg hmark beforeBase⟩

end Marker

/-- Actual document marker and existing S/T states supply the zero-floor
    opening facts. The T-side stream up to the marker is still an input,
    rather than a claim that all previous block transitions are closed. -/
lemma facts_of_marker {start tblock scan : SurfPos} {before sc prep : ScannerState}
    {ec : List Event} {c : Char}
    (s : BlockCarrier.SAccum start sc) (h0 : sc.flowLevel = 0)
    (beforeCorr : ScannerSurfCorr before tblock) (atMarker : atDocumentEnd before = true)
    (hmark : scanDocumentEnd before = .ok sc)
    (beforeBase : IndentStackBase.SentinelBase before)
    (clear : sc.directivesPresent = false)
    (t : TSLYamlStream start sc tblock ec [.endDocument] [])
    (marker : SCDocumentEnd tblock scan) (corr : ScannerSurfCorr sc scan)
    (hpre : scanNextToken_preprocess sc = .ok (some (prep,c))) :
    ZeroRouteOpenFacts start sc prep c := by
  obtain ⟨g,bl,f,ss,b,hs,hbl,hf,hp,hdir,hcorr,_,bundle⟩ := s
  have hsame := ScannerSurfCorr_unique hcorr corr
  subst ss
  have hb : b = false := by
    cases b with
    | false => rfl
    | true =>
      have ht := hdir rfl
      rw [clear] at ht
      cases ht
  subst b
  obtain ⟨next,tail,hneg⟩ :=
    marker_payment beforeCorr atMarker hmark beforeBase marker corr
  exact ⟨g,bl,bl,f,scan,tblock,ec,[.endDocument],hs,hbl,emptyTraceStack h0 hf,
    hp h0,corr,bundle,t.stream,
    (preprocess_base_events hpre bundle hneg []).trans t.events,
    fun hc => route_of_preprocess t.stream marker corr next tail hpre hc⟩

lemma openWithZeroRoute (sp_start : SurfPos) (sc s' : ScannerState) (h_ok : scanNextToken sc = .ok (some s'))
    (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (hO : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ZeroRouteOpenFacts sp_start sc s_prep c) :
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
                obtain ⟨sp_gram, sp_block, sp_base, sp_flow, sp_scan, sp_blockT, ev_c, ev_o, h_stream, h_stack,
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
                have h_route : FlowRoute sp_start sb 0 (ev_c ++ ev_o) ∧
                    0 ≤ minContentIndentOf s_flow_out := by
                  obtain ⟨land, hland, hr⟩ := h_side h_c
                  have hsame := ScannerSurfCorr_unique hbr hland
                  subst land
                  exact ⟨hr, Nat.zero_le _⟩
                exact ⟨sb, ev_c ++ ev_o, ⟨g', bl', fl', sn', sp_blockT, ev_c, ev_o, [] ++ ev_g, 0, q1, q2, hK, q6, q7 (by omega),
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


/-- Real full scanner opening following a real marker, with its closed
    grammatical stream and actual preprocessing-event equality preserved. -/
lemma openAfterMarker {start tblock scan : SurfPos} {before sc out : ScannerState}
    {ec : List Event}
    (s : BlockCarrier.SAccum start sc)
    (beforeCorr : ScannerSurfCorr before tblock) (atMarker : atDocumentEnd before = true)
    (hmark : scanDocumentEnd before = .ok sc)
    (beforeBase : IndentStackBase.SentinelBase before)
    (clear : sc.directivesPresent = false)
    (t : TSLYamlStream start sc tblock ec [.endDocument] [])
    (marker : SCDocumentEnd tblock scan) (corr : ScannerSurfCorr sc scan)
    (hok : scanNextToken sc = .ok (some out)) (h0 : sc.flowLevel = 0)
    (h1 : 1 ≤ out.flowLevel) :
    ∃ base, FlowInvAt start base (ec ++ [.endDocument]) out ∧
      BlockCarrier.SAccum start out := by
  obtain ⟨base,ev,hinv,prep,c,hpre,_,hgo⟩ :=
    openWithZeroRoute start sc out hok h0 h1
      (fun p d hp => facts_of_marker s h0 beforeCorr atMarker hmark beforeBase clear
        t marker corr hp)
  have hout := BlockCarrier.step s hok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bundle⟩ := s
  have hneg := (marker_payment beforeCorr atMarker hmark beforeBase marker corr).2.2
  have he := (preprocess_base_events hpre bundle hneg []).trans t.events
  have hev : ev = ec ++ [.endDocument] := congrArg Prod.fst (hgo.symm.trans he)
  exact ⟨base,hev ▸ hinv,hout⟩

#print axioms emptyTraceStack
#print axioms preprocess_base_events
#print axioms route_of_preprocess
#print axioms marker_payment
#print axioms facts_of_marker
#print axioms openWithZeroRoute
#print axioms openAfterMarker
end FlowBlockResearch.DocEndOpen
