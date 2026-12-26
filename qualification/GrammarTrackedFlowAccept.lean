import GrammarTrackedCut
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
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarTrackedFlowSeek (seek)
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
namespace L4YAML.Tests.Guards.GrammarTrackedFlowAccept

lemma aligned_piece {i : String} {s p t : ScannerState} {q r : SurfPos} {a b ps rs : List Bool} {x y : Role} {c : Char}
    {ks : Array (Option SurfPos)} {o : Option SurfPos} {old new : List Origin}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hpiece : Piece c q r a b x y ps rs)
    (ha : a.length=s.flowLevel) (hAlign : Aligned s ks o old)
    (hOld : ∀ n ∈ old, n.depth ≤ a.length)
    (hNew : ∀ n ∈ new, 0 < n.depth ∧ n.depth ≤ b.length)
    (hdelta : Delta a.length q x old new) (hquiet : ∀ n ∈ new, QuietAt n.depth a b x y ps rs)
    (hentry : s.inFlow=true → x=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)
    (hd : scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some t)) :
    ∃ ks' o', Aligned t ks' o' new ∧ (y=.fresh → t.simpleKeyAllowed=true ∧ t.explicitKeyLine=none) := by
  rw [ha] at hdelta
  have hbound : ∀ n ∈ old, n.depth ≤ s.flowLevel := by simpa [ha] using hOld
  have hpd := preprocess_preserves_flowLevel _ _ _ hp
  replace hd := peel_flowAdj hd
  cases hpiece with
  | openSeq _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    by_cases hflow : s.inFlow=true
    · rw [adOf_flow_prep path hflow hp]
      obtain ⟨active,h⟩ := aligned_open_seq hAlign hdelta hbound hflow hp hc (hentry hflow)
      exact ⟨_,_,h,fun _ => by simp [scanFlowSequenceStart]⟩
    · have hz : s.flowLevel=0 := by simp [ScannerState.inFlow] at hflow; omega
      have hn : new=[] := by
        cases he : new with
        | nil => rfl
        | cons n ns =>
          have hm : n ∈ new := by simp [he]
          have hpos := (hNew n hm).1
          rcases hdelta.1 n hm with h | ⟨h,_,_,_⟩
          · have := hbound n h; omega
          · omega
      subst new
      have hz' : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpd,hz]
      have hseed := Ledger.seed hz'
      exact ⟨#[none],none,⟨open_seq hseed.size hseed.sound (PreparedOrigin.none _),by simp,by simp⟩,fun _ => by simp [scanFlowSequenceStart]⟩
  | openMap _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    by_cases hflow : s.inFlow=true
    · rw [adOf_flow_prep path hflow hp]
      obtain ⟨active,h⟩ := aligned_open_map hAlign hdelta hbound hflow hp hc (hentry hflow)
      exact ⟨_,_,h,fun _ => by simp [scanFlowMappingStart]⟩
    · have hz : s.flowLevel=0 := by simp [ScannerState.inFlow] at hflow; omega
      have hn : new=[] := by
        cases he : new with
        | nil => rfl
        | cons n ns =>
          have hm : n ∈ new := by simp [he]
          have hpos := (hNew n hm).1
          rcases hdelta.1 n hm with h | ⟨h,_,_,_⟩
          · have := hbound n h; omega
          · omega
      subst new
      have hz' : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpd,hz]
      have hseed := Ledger.seed hz'
      exact ⟨#[none],none,⟨open_map hseed.size hseed.sound (PreparedOrigin.none _),by simp,by simp⟩,fun _ => by simp [scanFlowMappingStart]⟩
  | closeSeq _ _ =>
    have hpos : 0<s.flowLevel := by simp at ha; omega
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    rw [adOf_flow_prep path hf hp] at hd
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    have hks : ks ≠ #[] := by intro e; have hh := hAlign.ledger.size; simp [e] at hh; omega
    obtain ⟨ks',active,rfl⟩ := Array.exists_push_of_ne_empty hks
    exact ⟨ks',active,aligned_close_seq hAlign hdelta (by intro n hn; have := (hNew n hn).2; simp at ha; omega) hpos hp,by simp⟩
  | closeMap _ _ =>
    have hpos : 0<s.flowLevel := by simp at ha; omega
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    rw [adOf_flow_prep path hf hp] at hd
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t)
    have hks : ks ≠ #[] := by intro e; have hh := hAlign.ledger.size; simp [e] at hh; omega
    obtain ⟨ks',active,rfl⟩ := Array.exists_push_of_ne_empty hks
    exact ⟨ks',active,aligned_close_map hAlign hdelta (by intro n hn; have := (hNew n hn).2; simp at ha; omega) hpos hp,by simp⟩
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
    have hinput : t.input=p.input := by
      unfold scanFlowEntry at ht
      simp only [bind,Except.bind] at ht
      repeat' split at ht
      all_goals first | contradiction | (cases ht; simp [advance_input,ScannerState.emit])
    refine ⟨ks,none,aligned_reset hAlign hdelta hlt ?_ ?_ ?_ ?_,?_⟩
    · rw [scanFlowEntry_preserves_flowLevel _ _ ht,hpd]
    · rw [scanFlowEntry_preserves_simpleKeyStack _ _ ht,preprocess_preserves_simpleKeyStack _ _ _ hp]
    · rw [scanFlowEntry_preserves_explicitKeyStack _ _ ht,preprocess_preserves_explicitKeyStack _ _ _ hp]
    · rw [hinput,L4YAML.Proofs.TabIndentBridge.preprocess_input hp]
    · intro _
      unfold scanFlowEntry at ht
      simp only [bind,Except.bind] at ht
      repeat' split at ht
      all_goals first | contradiction | (cases ht; exact ⟨rfl,rfl⟩)

theorem accept_tracked_flow_cut {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : TrackedCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hf : FlowChar c)
    (hg : LandingGuards s p) (hstruct : scanNextToken_dispatchStructural p c = .ok none)
    (hcontent : ContentGuards p) :
    ∃ t, Recipe s (some t) ∧ TrackedCut i t := by
  obtain ⟨q,col,u,v,ps,live,ks,o,hq,hrole,hTape,hphase,hAlign,hreal,hfresh⟩ := ht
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
  rcases seek hTape hf hland hhead with ⟨_,_,_,hempty,_⟩ | ⟨r,k,x,y,qs,nextLive,hrel,hpiece,hrest,hdelta,hlock,hquiet⟩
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
      (fun n hn => (hTape.live_bounds n hn).2.2.1)
      (fun n hn => ⟨(hrest.live_bounds n hn).2.1,(hrest.live_bounds n hn).2.2.1⟩)
      hdelta hquiet hentry hd
    refine ⟨t,hrecipe,r,col,y,v,qs,nextLive,ks',o',?_,Or.inr htrole,?_,htsync,ha',fun _ => htreal,?_⟩
    · rw [surf_of_corr (prefix_input (.step path hrecipe.run)) htcorr]
    · rw [htstack]
      exact hrest
    · intro _ he
      exact hf' (htrole.symm.trans he)




#print axioms accept_tracked_flow_cut
#print axioms aligned_piece
end L4YAML.Tests.Guards.GrammarTrackedFlowAccept
