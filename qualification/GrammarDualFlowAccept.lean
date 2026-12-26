import GrammarDualFlowSeek
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerEkStack
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleFlowPlan (FlowReceipt)
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar read_seek_flow)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin QuietAt)
open L4YAML.Tests.Guards.GrammarExplicitSpanTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarDualCut (DualCut)
open L4YAML.Tests.Guards.GrammarTrackedFlowAccept (aligned_piece)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarDualFlowSeek (seek)
open L4YAML.Tests.Guards.GrammarTrackedCut (TrackedCut)
open L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarOriginLedger
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Tests.Guards.GrammarPhaseFlowAccept (Piece piece_sync)
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarSpanColonAccept (fresh_flow_flags)
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarDualFlowAccept

lemma aligned_explicit_piece {i : String} {s p t : ScannerState} {q r : SurfPos} {a b ps rs : List Bool} {x y : Role} {c : Char}
    {old new : List Origin}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hpiece : Piece c q r a b x y ps rs)
    (ha : a.length=s.flowLevel) (hAlign : ExplicitAligned s old)
    (hOld : ∀ n ∈ old, n.depth≤a.length) (hNew : ∀ n ∈ new, 0<n.depth ∧ n.depth≤b.length)
    (hdelta : ExplicitDelta a.length q x old new) (hquiet : ∀ n ∈ new, QuietAt n.depth a b x y ps rs)
    (hd : scanNextToken_dispatchFlowIndicators (adOf p) c=.ok (some t)) : ExplicitAligned t new := by
  rw [ha] at hdelta
  have hbound : ∀ n ∈ old, n.depth≤s.flowLevel := by simpa [ha] using hOld
  have hpd := preprocess_preserves_flowLevel _ _ _ hp
  have hps := preprocess_preserves_explicitKeyStack _ _ _ hp
  have hq : ¬ QuestionHead q := by
    intro hh
    have hhead := hh.1
    cases hpiece with
    | openSeq h _ | openMap h _ | closeSeq h _ | closeMap h _ | comma h _ _ => cases h <;> simp at hhead
  replace hd := peel_flowAdj hd
  cases hpiece with
  | openSeq _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    by_cases hf : s.inFlow=true
    · rw [adOf_flow_prep path hf hp]
      exact GrammarExplicitOriginAlignment.push hAlign hdelta hq hbound hf hp (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel p) (scanFlowSequenceStart_ek_pushed p)
    · have hz : s.flowLevel=0 := by simp [ScannerState.inFlow] at hf; omega
      have hn : new=[] := by
        cases he : new with
        | nil => rfl
        | cons n ns =>
          have hm : n ∈ new := by simp [he]
          have hpos := (hNew n hm).1
          have hle := hbound n (no_new_nonquestion hdelta hq n hm)
          omega
      subst new
      apply ExplicitAligned.seed
      rw [scanFlowSequenceStart_ek_pushed,Array.size_push,L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel,adOf_flowLevel,hpd]
      have he : (adOf p).explicitKeyStack=p.explicitKeyStack := by unfold adOf; split <;> rfl
      rw [he,hps,hAlign.size]
  | openMap _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    by_cases hf : s.inFlow=true
    · rw [adOf_flow_prep path hf hp]
      exact GrammarExplicitOriginAlignment.push hAlign hdelta hq hbound hf hp (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel p) (scanFlowMappingStart_ek_pushed p)
    · have hz : s.flowLevel=0 := by simp [ScannerState.inFlow] at hf; omega
      have hn : new=[] := by
        cases he : new with
        | nil => rfl
        | cons n ns =>
          have hm : n ∈ new := by simp [he]
          have hpos := (hNew n hm).1
          have hle := hbound n (no_new_nonquestion hdelta hq n hm)
          omega
      subst new
      apply ExplicitAligned.seed
      rw [scanFlowMappingStart_ek_pushed,Array.size_push,L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel,adOf_flowLevel,hpd]
      have he : (adOf p).explicitKeyStack=p.explicitKeyStack := by unfold adOf; split <;> rfl
      rw [he,hps,hAlign.size]
  | closeSeq _ _ =>
    have hpos : 0<s.flowLevel := by simp at ha; omega
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    rw [adOf_flow_prep path hf hp] at hd
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    exact GrammarExplicitOriginAlignment.pop hAlign hdelta (by intro n hn; have := (hNew n hn).2; simp at ha; omega) hpos hp
      (L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos p (by omega)) (scanFlowSequenceEnd_ekstack_popped p) (scanFlowSequenceEnd_ek_restored p)
  | closeMap _ _ =>
    have hpos : 0<s.flowLevel := by simp at ha; omega
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    rw [adOf_flow_prep path hf hp] at hd
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    exact GrammarExplicitOriginAlignment.pop hAlign hdelta (by intro n hn; have := (hNew n hn).2; simp at ha; omega) hpos hp
      (L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos p (by omega)) (scanFlowMappingEnd_ekstack_popped p) (scanFlowMappingEnd_ek_restored p)
  | comma _ hn hr =>
    have hpos : 0<s.flowLevel := by cases a <;> simp_all <;> omega
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    rw [adOf_flow_prep path hf hp] at hd
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    rename_i t ht
    have hlt : ∀ n ∈ new, n.depth<s.flowLevel := by
      intro n hn'
      have hnle := (hNew n hn').2
      have hne := no_live_after_comma hquiet hr n hn'
      omega
    exact GrammarExplicitOriginAlignment.reset hAlign hdelta hlt
      ((scanFlowEntry_preserves_flowLevel _ _ ht).trans hpd)
      ((scanFlowEntry_preserves_explicitKeyStack _ _ ht).trans hps)

theorem accept_dual_flow_cut {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : DualCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hf : FlowChar c)
    (hg : LandingGuards s p) (hstruct : scanNextToken_dispatchStructural p c = .ok none)
    (hcontent : ContentGuards p) :
    ∃ t, Recipe s (some t) ∧ DualCut i t := by
  obtain ⟨q,col,u,v,ps,live,ex,ks,o,hq,hrole,hTape,hphase,hAlign,hExplicit,hreal,hfresh⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r =>
      simp at hhead
      subst x
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases seek hTape hf hland hhead with ⟨_,_,_,hempty,_,_⟩ | ⟨r,k,x,y,qs,nextLive,nextEx,hrel,hpiece,hrest,hdelta,hex,hlock,hquiet,henotes⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) hempty
    simp [skipSep,skip,hhead] at hh
  · have hcorr : ScannerSurfCorr (adOf p) landing := by unfold adOf; split <;> exact ⟨hcl.1,hcl.2,hcl.3,hcl.4,hcl.5,hcl.6⟩
    have hstack : agrees (adOf p) s.flowStack.toList.reverse := by
      unfold agrees
      have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
      rw [he,L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
    have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hsyncp := FlowSync_preprocess s p c hp hsync
    have hsyncad : FlowSync (adOf p) := by unfold adOf; split <;> exact hsyncp
    have hrol : RoleRel s.flowStack.toList.reverse (nativeRole (adOf p)) x := by
      rcases hrole.trans hrel with hnil | hx
      · exact .inl hnil
      · by_cases hnil : s.flowStack.toList.reverse = []
        · exact .inl hnil
        · have hflow : s.inFlow = true := by
            have hh := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
            rw [hh]
            cases hz : s.flowStack.toList.reverse <;> simp_all
          have hprep := role_prepare_preserves hflow (hreal hnil) hp
          have had : nativeRole (adOf p) = nativeRole p := by unfold adOf nativeRole; split <;> rfl
          exact .inr (had.trans (hprep.trans hx))
    have hpr : s.inFlow = true → LastTokenReal s.tokens := by
      intro hf
      apply hreal
      intro he
      have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
      simp [he,hf] at hfa
    have hpsync := prep_sync path hphase hpr hp
    have hpsyncad : Sync (adOf p) ps (keyMark (adOf p).tokens (adOf p).simpleKey) := by
      unfold adOf
      split <;> exact ⟨hpsync.length,hpsync.base,hpsync.active,hpsync.parked⟩
    obtain ⟨t,hd,htcorr,htstack,htrole,htreal⟩ :=
      L4YAML.Tests.Guards.GrammarRoleFlowSeek.piece_receipt hpiece.erase hcorr hstack hsyncad hrol
    have hrecipe : Recipe s (some t) := .flow hp hg hstruct hcontent hd
    have htsync := piece_sync hpiece hpsyncad hsyncad hd
    have halen : s.flowStack.toList.reverse.length = s.flowLevel := by
      have h := agreesSize hstack hsyncad
      rw [adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp] at h
      exact h.symm
    have hentry : s.inFlow=true → x=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none := by
      intro hf hx
      have hn : s.flowStack.toList.reverse ≠ [] := by
        intro he
        simp [he] at halen
        simp [ScannerState.inFlow,←halen] at hf
      exact hfresh hf ((hrole.trans hrel).resolve_left hn |>.trans hx)
    obtain ⟨ks',o',ha',hf'⟩ := aligned_piece path hp hcl hpiece halen hAlign
      (fun n hn => (hTape.erase.live_bounds n hn).2.2.1)
      (fun n hn => ⟨(hrest.erase.live_bounds n hn).2.1,(hrest.erase.live_bounds n hn).2.2.1⟩)
      hdelta hquiet hentry hd
    have hex' := aligned_explicit_piece path hp hpiece halen hExplicit
      (fun n hn => (hTape.explicit_bounds n hn).2.2.1)
      (fun n hn => ⟨(hrest.explicit_bounds n hn).2.1,(hrest.explicit_bounds n hn).2.2.1⟩)
      hex henotes hd
    refine ⟨t,hrecipe,r,col,y,v,qs,nextLive,nextEx,ks',o',?_,Or.inr htrole,?_,htsync,ha',hex',fun _ => htreal,?_⟩
    · rw [surf_of_corr (prefix_input (.step path hrecipe.run)) htcorr]
    · rw [htstack]
      exact hrest
    · intro _ he
      exact hf' (htrole.symm.trans he)





#print axioms accept_dual_flow_cut
end L4YAML.Tests.Guards.GrammarDualFlowAccept
