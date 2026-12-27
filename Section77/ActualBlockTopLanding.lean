import RootAtomTransition
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.RootAtomNext
open L4YAML.Tests.Guards.RootAtomTransition
open L4YAML.Tests.Guards.CompletedDanglingColon
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.LineOpenGuard
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.CloseStaleExplicitKey
namespace L4YAML.Tests.Guards.ActualBlockTopLanding

lemma topLanding_actual {input : String} {sc s_prep s' : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (hf : sc.flowLevel = 0)
    (hstep : scanNextToken sc = .ok (some s'))
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hS : scanNextToken_dispatchStructural s_prep c = .ok none) (h_nl : NodeLast sc)
    (R : ¬ ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
      GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0) :
    (s_prep.col : Int) = s_prep.currentIndent ∧ s_prep.simpleKey.possible = true ∧
      s_prep.simpleKey.pos.col = s_prep.col ∧
      ∃ e, 1 < s_prep.indents.size ∧ s_prep.indents.back? = some e ∧ e.column = (s_prep.col : Int) := by
  letI : L4YAML.Proofs.StreamContinuation.CanStep sc := ⟨_, hstep⟩
  obtain ⟨sp, h_corr⟩ := corr_of_prefix path
  have h_base := base_of_prefix path
  have h_mono := (bundle_of_prefix path).mono
  have h_ls := fun hcol => node_last_col0_flag path hf h_nl hcol
  have h_bare := block_step_bare hstep h_pre hS
  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, hf]; rfl
  obtain ⟨h_ct, h_rl⟩ := h_nl.completedTail
  have h_base' := L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base
  have h_mono' := L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono
  have h_land : s_prep.simpleKeyAllowed = true ∧
      (s_prep.currentIndent ≤ (s_prep.col : Int) ∨ s_prep.indents.size ≤ 1) ∧
      s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.col = s_prep.col := by
    by_cases hz : sp.col = 0
    · have hcol0 : sc.col = 0 := by rw [← h_corr.col_eq]; exact hz
      refine ⟨L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_mono (h_ls hcol0) h_pre, ?_,
        L4YAML.Proofs.StreamAccum.preprocess_saved_key_col (h_ls hcol0) h_nf h_pre⟩
      have h_nic : sc.needIndentCheck = true :=
        (nodeArmed_of_prefix path hf h_nl).resolve_right (by omega)
      obtain ⟨s_u, s_skip, hsk, -, -⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h_pre
      exact L4YAML.Proofs.IndentStackCover.preprocess_top_le_col_of_armed hsk
        (by
          unfold ScannerState.inFlow
          rw [L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_flowLevel sc s_skip hsk, hf]; rfl)
        (L4YAML.Scanner.skipToContent_needIndentCheck_mono hsk h_nic) h_pre
    · obtain ⟨sp_mid, sp_ws, sp_p, h_disj, h_ws, -, h_corr_p, h_pk, -⟩ :=
        L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp s_prep c h_corr h_pre
      rcases h_disj with ⟨-, -, -, h_save⟩ | ⟨rfl, -⟩
      · exact ⟨(h_save hz h_nf).2.2.1, (h_save hz h_nf).2.2.2, (h_save hz h_nf).1, (h_save hz h_nf).2.1⟩
      · exfalso
        have h_eq : sp_p = sp_ws := by
          cases h_pk with
          | inl h => exact h
          | inr h => rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre] at h; cases h
        subst h_eq
        exact R ⟨_, _, h_corr, h_corr_p, h_ws, hz⟩
  have h_lv : (s_prep.indents.any fun e => e.column == (s_prep.col : Int)) = true := by
    cases h_op : s_prep.indents.any fun e => e.column == (s_prep.col : Int) with
    | true => rfl
    | false =>
      exact (L4YAML.Proofs.StreamAccum.bareDocument_refutes_landing h_bare h_pre
        (L4YAML.Proofs.StreamAccum.notBoundary_of_col0 (structural_none_boundary hS)) h_nf h_land.1 h_base
        h_op h_ct).elim
  have hsz : 1 < s_prep.indents.size := by
    rcases Nat.lt_or_ge 1 s_prep.indents.size with h | h
    · exact h
    · rw [sentinel_no_level h_base' h] at h_lv; cases h_lv
  have h_le : s_prep.currentIndent ≤ (s_prep.col : Int) := h_land.2.1.elim id (fun h => by omega)
  obtain ⟨i, hi, hcol⟩ := Array.any_eq_true.mp h_lv
  have hcol' : s_prep.indents[i].column = (s_prep.col : Int) := by simpa using hcol
  have h_ge := h_mono'.le_currentIndent _ (Array.getElem_mem hi)
  have h_eq : (s_prep.col : Int) = s_prep.currentIndent := by omega
  obtain ⟨e, hb⟩ : ∃ e, s_prep.indents.back? = some e := by
    cases hb : s_prep.indents.back? with
    | some e => exact ⟨e, rfl⟩
    | none => simp [Array.back?] at hb; omega
  have he_col : e.column = (s_prep.col : Int) := by
    have h := h_eq
    unfold ScannerState.currentIndent at h
    rw [hb] at h
    exact h.symm
  exact ⟨h_eq, h_land.2.2.1, h_land.2.2.2, e, hsz, hb, he_col⟩

lemma stayTop_actual_indicator {input : String} {sc s_prep s' : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (hf : sc.flowLevel = 0)
    (hstep : scanNextToken sc = .ok (some s'))
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (hG : BlockGate s_prep c)
    (h_c : IndicatorStep s_prep s' c) (hc : c = '-' ∨ c = '?') (h_nl : NodeLast sc) :
    (s_prep.col : Int) = s_prep.currentIndent ∧
      (¬ ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
        GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0) ∧
      ∃ ks, StayTop s_prep c ks ∧ (c = '-' → levelsOf s_prep = ⟨s_prep.col, true, false⟩ :: ks) := by

  have h_nf : s_prep.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre, hf]; rfl
  obtain ⟨h_ct, h_rl⟩ := h_nl.completedTail
  have R : ¬ ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_prep ∧
      GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0 := by
    rintro ⟨sp_scan, sp_prep, h1, h2, hws, hne⟩
    exact L4YAML.Proofs.LineOpenGuard.LineNodeStop.no_indicator_across_whites
      ((nodeRest_of_prefix hstep path hf h_nl h1).resolve_left hne) hws
      (L4YAML.Proofs.LineOpenGuard.head_of_peek h2
        (L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)) hc
  obtain ⟨h_eq, -, -, e, hsz, hb, he_col⟩ := topLanding_actual path hf hstep h_pre hG.1 h_nl R
  obtain ⟨ks, hks⟩ := levelsOf_top hsz hb
  have h_nfa : (adOf s_prep).inFlow = false := by unfold adOf; split <;> exact h_nf
  refine ⟨h_eq, R, ?_⟩
  cases he : e.isSequence with
  | true =>
    have hf : frameOf s_prep.tokens e = [⟨s_prep.col, true, false⟩] := by
      rw [frameOf_seq _ he]; simp [FrameLevel.ofEntry, he, he_col]
    rw [hf] at hks
    rcases hc with rfl | rfl
    · exact ⟨ks, .inl (by simpa using hks), fun _ => by simpa using hks⟩
    · exfalso
      have h_as := L4YAML.Proofs.StreamAccum.seqTop_refuted_at_question h_c.2 h_nfa
      rw [L4YAML.Proofs.StreamAccum.atSequenceIndent_disp] at h_as
      unfold atSequenceIndent at h_as
      rw [hb] at h_as
      simp [he, he_col] at h_as
  | false =>
    rcases hc with rfl | rfl
    · have hmap : atMappingIndent (adOf s_prep) = true := by
        unfold adOf; split <;> simp [atMappingIndent, hb, he, he_col]
      have hopen := (L4YAML.Proofs.StreamAccum.blockEntry_landing_openSeq h_pre h_ct h_nf h_c.2).resolve_left
        (by rw [hmap]; simp)
      have ht : (adOf s_prep).tokens = s_prep.tokens := by unfold adOf; split <;> rfl
      have hc' : (adOf s_prep).col = s_prep.col := by unfold adOf; split <;> rfl
      have hopen' : sameIndentSequenceOpen (adOf s_prep).tokens ((adOf s_prep).col : Int) = true := hopen
      rw [ht, hc'] at hopen'
      have hf : frameOf s_prep.tokens e = [FrameLevel.seq s_prep.col, FrameLevel.map s_prep.col] := by
        unfold frameOf; simp [he, hopen', FrameLevel.ofEntry, he_col]
      rw [hf] at hks
      exact ⟨FrameLevel.map s_prep.col :: ks, .inl (by simpa using hks), fun _ => by simpa using hks⟩
    · rcases frameOf_cases s_prep.tokens e with hf | hf
      · rw [hf] at hks
        exact ⟨ks, .inr ⟨rfl, by simpa [FrameLevel.ofEntry, he, he_col] using hks⟩,
          fun h => absurd h (by decide)⟩
      · rw [hf] at hks
        exact ⟨ks, .inl (by simpa [FrameLevel.ofEntry, he, he_col] using hks),
          fun h => absurd h (by decide)⟩

/-- The scanner's rearmed nonstructural successor of a completed node
lands exactly on an existing frame; this is independent of any trace or
grammar fold. -/
lemma topLanding_rearmed {input : String} {sc p q : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (hf : sc.flowLevel = 0)
    (hstep : scanNextToken sc = .ok (some q))
    (hpre : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hS : scanNextToken_dispatchStructural p c = .ok none)
    (hn : NodeLast sc) (ha : p.simpleKeyAllowed = true) :
    (p.col : Int) = p.currentIndent ∧ 1 < p.indents.size ∧
      p.currentIndent ≤ sc.currentIndent ∧ p.simpleKey.possible = true ∧
      p.simpleKey.pos.col = p.col := by
  have hB := bundle_of_prefix path
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hpre,hf]
    rfl
  have hnic := preprocess_nic_false_of_noflow _ _ _ hpre hnf
  have hfloor := (L4YAML.Proofs.ColFloor.preprocess_colfloor hpre hB.cf hB.base).floor hnic
  have hB' := L4YAML.Proofs.IndentStackBase.preprocess_base hpre hB.base
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hB.mono
  have hct := hn.completedTail.1
  have hl : (p.indents.any fun e => e.column == (p.col : Int)) = true := by
    cases he : (p.indents.any fun e => e.column == (p.col : Int)) with
    | true => rfl
    | false =>
      exact (bareDocument_refutes_landing (block_step_bare hstep hpre hS) hpre
        (notBoundary_of_col0 (structural_none_boundary hS)) hnf ha hB.base he hct).elim
  have hsz : 1 < p.indents.size := by
    by_cases h : 1 < p.indents.size
    · exact h
    · rw [sentinel_no_level hB' (by omega)] at hl
      cases hl
  obtain ⟨j,hj,hpos⟩ := Array.any_eq_true.mp hl
  have hcol : p.indents[j].column = (p.col : Int) := by simpa using hpos
  have hge := hm.le_currentIndent _ (Array.getElem_mem hj)
  have heq : (p.col : Int) = p.currentIndent := by omega
  obtain ⟨u,w,hw,hu,hcases⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have hwA : w.simpleKeyAllowed = true := by
    have huuA : u.simpleKeyAllowed = true := by
      rw [hu,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        saveSimpleKey_allowed] at ha
      exact ha
    rcases hcases with rfl | rfl
    · exact huuA
    · exact (L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed _ _).symm ▸ huuA
  obtain ⟨hposs,hkcol⟩ := preprocess_saved_key_col_of_walk hw hwA hnf hpre
  exact ⟨heq,hsz,preprocess_currentIndent_le hpre hB.mono hB.base,hposs,hkcol⟩

/-- A rearmed block preprocessing step really allocated a fresh pair
after the entire old stream and the popped block frames. No old key's
reservation can masquerade as the next sibling's. -/
lemma fresh_block_slots {sc p : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hf : p.inFlow = false) (ha : p.simpleKeyAllowed = true) :
    ∃ E : List PT, p.tokens.toList = sc.tokens.toList ++ E ++
        [⟨p.simpleKey.pos,.placeholder,p.simpleKey.pos⟩,⟨p.simpleKey.pos,.placeholder,p.simpleKey.pos⟩] ∧
      (∀ t ∈ E, t.val = .blockEnd) ∧
      p.simpleKey.possible = true ∧ p.simpleKey.tokenIndex = sc.tokens.size + E.length ∧
      p.simpleKey.pos = p.currentPos := by
  obtain ⟨u,w,hw,hu,hcases⟩ := preprocess_save_elim hpre
  have htok := skipToContent_preserves_tokens sc w hw
  have huF : u.inFlow = false := by
    rwa [hu,closeStaleExplicitKey_inFlow,saveSimpleKey_inFlow] at hf
  have huA : u.simpleKeyAllowed = true := by
    rwa [hu,closeStaleExplicitKey_simpleKeyAllowed,saveSimpleKey_allowed] at ha
  obtain ⟨E,hE,hEv⟩ : ∃ E : List PT, u.tokens.toList = sc.tokens.toList ++ E ∧
      (∀ t ∈ E, t.val = .blockEnd) := by
    rcases hcases with rfl | rfl
    · exact ⟨[],by simp [htok],by simp⟩
    · obtain ⟨E,h1,h2⟩ := unwind_toks w w.col
      exact ⟨E,by simpa [htok] using h1,fun t ht => (h2 t ht).1⟩
  refine ⟨E,?_,hEv,?_,?_,?_⟩
  · rw [hu,closeStaleExplicitKey_tokens,closeStaleExplicitKey_simpleKey]
    unfold saveSimpleKey
    simp [huF,huA,ScannerState.emit,ScannerState.currentPos,hE,List.append_assoc]
  · rw [hu,closeStaleExplicitKey_simpleKey]
    unfold saveSimpleKey
    simp [huF,huA]
  · rw [hu,closeStaleExplicitKey_simpleKey]
    unfold saveSimpleKey
    have hsize := congrArg List.length hE
    simp [huF,huA]; simpa using hsize
  · rw [hu,closeStaleExplicitKey_simpleKey]
    unfold saveSimpleKey
    simp [huF,huA,ScannerState.emit,ScannerState.currentPos]

/-- On a completed node's line, its next successful step is the resolving
colon. This applies at every actual block nesting level. -/
lemma unarmed_node_colon_actual {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hf : s.flowLevel = 0)
    (hn : NodeLast s) (ha : p.simpleKeyAllowed = false) :
    c = ':' ∧ scanValue (adOf p) = .ok q ∧ p.indents = s.indents ∧ p.tokens = s.tokens := by
  letI : L4YAML.Proofs.StreamContinuation.CanStep s := ⟨_, hstep⟩
  obtain ⟨⟨hr,t,ht,htc⟩,_⟩ := hn.completedTail
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hpf : p.inFlow = false := by unfold ScannerState.inFlow; rw [hfl,hf]; rfl
  have hsflag : s.simpleKeyAllowed = false := by
    by_cases he : s.simpleKeyAllowed = true
    · have h := preprocess_simpleKeyAllowed_mono he hpre
      rw [ha] at h
      cases h
    · simpa using he
  have hsnf : s.inFlow = false := by unfold ScannerState.inFlow; rw [hf]; rfl
  have hsnic : s.needIndentCheck = false := by
    by_cases he : s.needIndentCheck = true
    · have h := (repInv_of_prefix path).1.armed hsnf he
      rcases h with h | h
      · rw [hsflag] at h; cases h
      · rw [nodeLast_allow_false path hn] at h; cases h
    · simpa using he
  have hcol : 0 < s.col := by
    by_cases he : s.col = 0
    · have h := node_last_col0_flag path hf hn he
      rw [hsflag] at h; cases h
    · omega
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  have hspc : 0 < sp.col := by rwa [hcorr.col_eq]
  have hrest := (nodeRest_of_prefix hstep path hf hn hcorr).resolve_left (by omega)
  obtain ⟨mid,ws,land,hcases,hws,hcomment,hcp,hland,_⟩ :=
    preprocess_some_ssl_comments_anyCol s sp p c hcorr hpre
  rcases hcases with ⟨_,_,_,hc⟩ | ⟨rfl,_,hind,hkeep,_⟩
  · have h := (hc (by omega) hpf).2.2.1
    rw [ha] at h; cases h
  · have hpk := preprocess_peek_eq s p c hpre
    have hland' : land = ws := by
      rcases hland with h | h
      · exact h
      · rw [hpk] at h; cases h
    obtain ⟨w,_,hwcol,_⟩ := whites_bytes hws
    have hpc : 0 < p.col := by rw [←hcp.col_eq,hland',hwcol]; omega
    have hnw := nonstructural_no_ws hpre hstep hpc
    have hnw' : ¬(c = ' ' ∨ c = '\t') := by rintro (rfl | rfl) <;> cases hnw
    have hch : ws.chars.head? = some c := by
      rw [←hland']; exact (peek_eq_head_of_corr hcp).symm.trans hpk
    have hstop := hrest.across_whites hws hch hnw'
    have hkeep' := hkeep hsnic hsflag
    have hlast := preprocess_lastRealTokenVal_of_indents_eq (hind hsnic) hr hpre
    exact ⟨(node_stop_step_colon hstep hpre hpc hpf ha (hlast.trans ht) htc hstop).1,
      (node_stop_step_colon hstep hpre hpc hpf ha (hlast.trans ht) htc hstop).2,
      hind hsnic,hkeep'.2.1⟩

/-- Behind a completed node, rearmed ordinary content at a block level
is a dangling candidate key, never a fresh unrelated value. The actual
scanner guard records its position along with the fresh reserved slots. -/
lemma rearmed_body_dangling_actual {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true)
    (hAmp : c ≠ '&') (hTag : c ≠ '!') :
    danglingNodePos? q = some p.currentPos ∧
      (p.col : Int) = p.currentIndent ∧ p.currentIndent ≤ s.currentIndent ∧
      s.tokens.size ≤ p.simpleKey.tokenIndex ∧
      p.simpleKey.tokenIndex+2 = p.tokens.size ∧
      p.simpleKey.pos = p.currentPos := by
  obtain ⟨heq,hsz,hwidth,hposs,hkcol⟩ :=
    topLanding_rearmed path hf hstep hpre hG.1 hn ha
  have hpflow : p.flowLevel = 0 := by rwa [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre]
  have hnf : p.inFlow = false := by simp [ScannerState.inFlow,hpflow]
  have hadfl : (adOf p).flowLevel = p.flowLevel := adOf_flowLevel p
  have hqflow : q.flowLevel = 0 := by rw [dispatchContent_preserves_flowLevel _ _ _ hC.2.2,hadfl,hpflow]
  have hqnf : q.inFlow = false := by simp [ScannerState.inFlow,hqflow]
  have ht := preprocess_realPrev hn.completedTail.2.prev hpre
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadi : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
  have hadc : (adOf p).col = p.col := by unfold adOf; split <;> rfl
  have hadp : (adOf p).currentPos = p.currentPos := by unfold adOf; split <;> rfl
  have hpopen : (p.indents.any fun e => e.column == (p.col : Int)) = true := by
    have hB := L4YAML.Proofs.IndentStackBase.preprocess_base hpre (base_of_prefix path)
    have hM := L4YAML.Proofs.IndentStackMono.preprocess_mono hpre (bundle_of_prefix path).mono
    have hb : 0 < p.indents.size := by omega
    rw [Array.any_eq_true]
    refine ⟨p.indents.size-1,by omega,?_⟩
    unfold ScannerState.currentIndent at heq
    have hh : p.indents.back? = some p.indents[p.indents.size-1] := by
      rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by omega)]
    rw [hh] at heq
    simpa using heq.symm
  have hd := danglingPark_of_dispatch_body hC.2.2 hAmp hTag hqnf
      (by rwa [hadt]) (by rwa [hadi,hadc])
  rw [hadp] at hd
  obtain ⟨E,hT,hE,hP,hI,hpos⟩ := fresh_block_slots hpre hnf ha
  have hsize := congrArg List.length hT
  simp at hsize
  exact ⟨hd,heq,hwidth,by omega,by omega,hpos⟩

#print axioms rearmed_body_dangling_actual
#print axioms unarmed_node_colon_actual
#print axioms fresh_block_slots
#print axioms topLanding_rearmed
#print axioms topLanding_actual
#print axioms stayTop_actual_indicator
end L4YAML.Tests.Guards.ActualBlockTopLanding
