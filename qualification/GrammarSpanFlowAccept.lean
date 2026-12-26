import GrammarKeySpanCut
import GrammarPhaseFlowAccept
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
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
open L4YAML.Tests.Guards.GrammarKeySpanTape
open L4YAML.Tests.Guards.GrammarKeySpanCut (KeySpanCut SpanNote)
open L4YAML.Tests.Guards.GrammarPhaseFlowAccept (Piece fragment_seek piece_sync)
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (PhaseCut)
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarSpanFlowAccept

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
  | @keySpan origin s k f a b u v w ps qs rs started hstart hhead hspan hline hcol hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,rfl,hrole,hskip⟩ | ⟨r,d,x,y,zs,hrel,hp,ht⟩
    · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head? = some c := hskip ▸ hch
      cases hcol
      simp at hh
      subst c
      simp [FlowChar] at hc
    · exact .inr ⟨r,d,x,y,zs,hrel,hp,.keySpan true (by simp) hhead hspan hline hcol ht hr⟩

theorem accept_span_flow_cut {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : KeySpanCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hf : FlowChar c)
    (hg : LandingGuards s p) (hstruct : scanNextToken_dispatchStructural p c = .ok none)
    (hcontent : ContentGuards p) :
    ∃ t, Recipe s (some t) ∧ KeySpanCut i t := by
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



#print axioms tape_seek
#print axioms accept_span_flow_cut
end L4YAML.Tests.Guards.GrammarSpanFlowAccept
