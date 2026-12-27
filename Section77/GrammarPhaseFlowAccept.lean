import GrammarAlignedEntryPhase
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleFlowPlan (FlowReceipt)
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar read_seek_flow)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarEntryPhaseTape
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (PhaseCut)
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarPhaseFlowAccept

inductive Piece : Char → SurfPos → SurfPos → List Bool → List Bool → Role → Role →
    List Bool → List Bool → Prop where
  | openSeq {s m stack before ps} : GLit '[' s m → Can (!stack.isEmpty) .starter before →
      Piece '[' s m stack (true::stack) before .fresh ps (false::ps)
  | closeSeq {s m stack before p ps} : GLit ']' s m → (stack = [] → TrailingOk m.chars) →
      Piece ']' s m (true::stack) stack before .json (p::ps) ps
  | openMap {s m stack before ps} : GLit '{' s m → Can (!stack.isEmpty) .starter before →
      Piece '{' s m stack (false::stack) before .fresh ps (false::ps)
  | closeMap {s m stack before p ps} : GLit '}' s m → (stack = [] → TrailingOk m.chars) →
      Piece '}' s m (false::stack) stack before .json (p::ps) ps
  | comma {s m stack before p ps} : GLit ',' s m → (!stack.isEmpty) = true → before ≠ .fresh →
      Piece ',' s m stack stack before .fresh (p::ps) (false::ps)

lemma Piece.erase {c s m a b u v ps rs} (h : Piece c s m a b u v ps rs) :
    L4YAML.Tests.Guards.GrammarRoleFlowSeek.Piece c s m a b u v := by
  cases h with
  | openSeq h hr => exact .openSeq h hr
  | closeSeq h ht => exact .closeSeq h ht
  | openMap h hr => exact .openMap h hr
  | closeMap h ht => exact .closeMap h ht
  | comma h hm hr => exact .comma h hm hr

lemma fragment_seek {s m q : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Fragment s m a b u v ps rs) (hc : FlowChar c) (hq : skipSep s = q)
    (hch : q.chars.head? = some c) :
    (a = b ∧ ps = rs ∧ RoleRel a u v ∧ skipSep m = q) ∨ Piece c q m a b u v ps rs := by
  cases h with
  | @neutral a u act p z ps h hn hp =>
    rcases read_seek_flow h hn hc hq hch with ⟨hs,hact⟩ | ⟨rfl,rfl,hl⟩
    · rcases hact with rfl | he
      · cases hp
        exact .inl ⟨rfl,rfl,Or.inr rfl,hs⟩
      · have hnil : a = [] := by cases a <;> simp_all
        have hsame : z = p := by
          subst a
          cases h <;> simp_all [Need,PhaseAction]
        cases hsame
        exact .inl ⟨rfl,rfl,Or.inl hnil,hs⟩
    · cases hp
      exact .inr (.comma hl hn.1 hn.2)
  | seqOpen h hr =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.openSeq (.mk _ _) hr)
  | seqClose h ht =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.closeSeq (.mk _ _) ht)
  | mapOpen h hr =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.openMap (.mk _ _) hr)
  | mapClose h ht =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq; subst q
    cases h; simp at hch; subst c
    exact .inr (.closeMap (.mk _ _) ht)

theorem tape_seek {s f q : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Tape s f a b u v ps rs) (hc : FlowChar c) (hq : skipSep s = q) (hch : q.chars.head? = some c) :
    (a = b ∧ ps = rs ∧ RoleRel a u v ∧ skipSep f = q) ∨
      ∃ r k x y qs, RoleRel a u x ∧ Piece c q r a k x y ps qs ∧ Tape r f k b y v qs rs := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,Or.inr rfl,hq⟩
  | atom h =>
    rcases fragment_seek h hc hq hch with h0 | hp
    · exact .inl h0
    · exact .inr ⟨_,_,_,_,_,Or.inr rfl,hp,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,rfl,hrole,hskip⟩ | ⟨r,k,x,y,qs,hrel,hp,ht⟩
    · rcases ih2 hskip with ⟨rfl,rfl,hr',hf⟩ | ⟨r,k,x,y,qs,hr',hp,ht⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hr',hf⟩
      · exact .inr ⟨r,k,x,y,qs,hrole.trans hr',hp,ht⟩
    · exact .inr ⟨r,k,x,y,qs,hrel,hp,.append ht hr⟩

theorem piece_sync {s t : ScannerState} {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    {c : Char} (h : Piece c q r a b u v ps rs)
    (hp : Sync s ps (keyMark s.tokens s.simpleKey))
    (hf : FlowSync s) (hd : scanNextToken_dispatchFlowIndicators s c = .ok (some t)) :
    Sync t rs (activeMark t) := by
  have hsize := hf.2.trans hf.1.symm
  replace hd := peel_flowAdj hd
  cases h with
  | openSeq _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    exact seq_open_sync hp hsize
  | openMap _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    subst t
    exact map_open_sync hp hsize
  | closeSeq _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t; apply seq_close_sync hp (by omega) hsize)
  | closeMap _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t; apply map_close_sync hp (by omega) hsize)
  | comma _ _ _ =>
    simp [bind,Except.bind,pure,Except.pure] at hd
    repeat' split at hd
    all_goals first | contradiction | (simp at hd; subst t; exact comma_sync hp (by simp [ScannerState.inFlow]; omega) (by assumption))

theorem accept_phase_flow_cut {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : PhaseCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hf : FlowChar c)
    (hg : LandingGuards s p) (hstruct : scanNextToken_dispatchStructural p c = .ok none)
    (hcontent : ContentGuards p) :
    ∃ t, Recipe s (some t) ∧ PhaseCut i t := by
  obtain ⟨q,col,u,v,ps,hq,hrole,hTape,hphase,hreal⟩ := ht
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
  rcases tape_seek hTape hf hland hhead with ⟨_,_,_,hempty⟩ | ⟨r,k,x,y,qs,hrel,hpiece,hrest⟩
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
    refine ⟨t,hrecipe,r,col,y,v,qs,?_,Or.inr htrole,?_,htsync,fun _ => htreal⟩
    · rw [surf_of_corr (prefix_input (.step path hrecipe.run)) htcorr]
    · rw [htstack]
      exact hrest


#print axioms accept_phase_flow_cut
#print axioms tape_seek
#print axioms piece_sync
end L4YAML.Tests.Guards.GrammarPhaseFlowAccept
