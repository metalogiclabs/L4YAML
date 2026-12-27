import GrammarOwnedFlowAccept
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Need)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleIndicators
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment PhaseAction)
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarOwnedCut (OwnedCut NativeLiteralReceipt)
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarTrackedCut (TrackedCut)
open L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Proofs.ScannerEkStack
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Tests.Guards.GrammarSpanQuestionAccept (fragment_seek)
open L4YAML.Tests.Guards.GrammarKeySpanCut (KeySpanCut)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarOwnedQuestionAccept

theorem tape_seek {s f q : SurfPos} {a b ps rs : List Bool} {u v : Role} {live ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps rs live ex floor lock) (hf : a ≠ []) (hq : skipSep s=q)
    (hc : q.chars.head? = some '?') (hb : q.chars[1]?.all isBlankBool = true) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep f=q ∧ live=[] ∧ ex=[]) ∨
    ∃ r nextLive nextEx, u=.fresh ∧ GLit '?' q r ∧ blankHead r.chars=true ∧ ps.head?=some false ∧
      Tape r f a b .mid v ps rs nextLive nextEx floor lock ∧ Delta a.length q .fresh live nextLive ∧ ExplicitDelta a.length q .fresh ex nextEx := by
  induction h with
  | nil _ => exact .inl ⟨rfl,rfl,Or.inr rfl,hq,rfl,rfl⟩
  | atom h ha hb' hquiet _ =>
    rcases fragment_seek h hf hq hc hb with ⟨rfl,rfl,hrole,hs⟩ | ⟨rfl,rfl,rfl,rfl,hl,hblank,hp⟩
    · exact .inl ⟨rfl,rfl,hrole,hs,rfl,rfl⟩
    · exact .inr ⟨_,[],[],rfl,hl,hblank,hp,.nil hb',Delta.same _ _ _ _,ExplicitDelta.same _ _ _ _⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hf hq with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,ls,es,hu,hlit,hblank,hp,ht,hd,hex⟩
    · rcases ih2 hf hskip with ⟨rfl,rfl,hr',hf',_,_⟩ | ⟨r,ls,es,hu,hlit,hblank,hp,ht,hd,hex⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hr',hf',rfl,rfl⟩
      · exact .inr ⟨r,ls,es,(hrole.resolve_left hf).trans hu,hlit,hblank,hp,ht,hd,hex⟩
    · exact .inr ⟨r,ls,es,hu,hlit,hblank,hp,.append ht hr,hd,hex⟩
  | @pending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hspan hline hcol hl hr hfloor hlock ih1 =>
    exact False.elim (key_head_no_question ((hhead.symm.trans hq) ▸ hkey) hc hb)
  | @started origin s k f a b u v w ps qs rs live explicit floor lock hne hhead hspan hline hcol hl hr hfloor hlock ih1 =>
    rcases ih1 hf hq with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,ls,es,hu,hlit,hblank,hp,ht,hd,hex⟩
    · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head? = some '?' := hskip ▸ hc
      cases hcol; simp at hh
    · exact .inr ⟨r,_,es,hu,hlit,hblank,hp,.started hne hhead hspan hline hcol ht hr hfloor hlock,Delta.keep hd _,hex⟩

  | @explicitPending origin k f owner u v w ps qs rs floor lock hrole hne hkey hhead hcol hl hr hfloor hlock ih1 =>
    rcases ih1 hf hq with ⟨_,_,_,hskip,_,_⟩ | ⟨r,ls,es,hu,hlit,hblank,hp,ht,hd,hex⟩
    · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head?=some '?' := hskip ▸ hc
      cases hcol; simp at hh
    · let n : Origin := ⟨owner.length,origin,k⟩
      have he := hhead.symm.trans hq
      exact .inr ⟨r,ls,n::es,hu,hlit,hblank,hp,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,
        ExplicitDelta.start hex n rfl he rfl (he ▸ hkey)⟩
  | @explicitStarted origin s k f a b u v w ps qs rs live explicit floor lock hne hkey hhead hcol hl hr hfloor hlock ih1 =>
    rcases ih1 hf hq with ⟨rfl,rfl,hrole,hskip,rfl,rfl⟩ | ⟨r,ls,es,hu,hlit,hblank,hp,ht,hd,hex⟩
    · have he : skipSep k=k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head?=some '?' := hskip ▸ hc
      cases hcol; simp at hh
    · exact .inr ⟨r,ls,_,hu,hlit,hblank,hp,.explicitStarted hne hkey hhead hcol ht hr hfloor hlock,hd,ExplicitDelta.keep hex _⟩

theorem accept_owned_question {i : String} {s p : ScannerState}
    (path : ScanPrefix i s) (ht : OwnedCut i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,'?')))
    (hb : (p.peekAt? 1).all isBlankBool = true)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent)) :
    ∃ t, Recipe s (some t) ∧ NativeLiteralReceipt p t '?' ∧ OwnedCut i t := by
  obtain ⟨q,col,u,v,ps,live,ex,ks,o,hq,hrole,hTape,hphase,hAlign,hExplicit,hreal,hfresh⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '?' hp
  have hhead := (peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hb' : landing.chars[1]?.all isBlankBool = true := by
    rwa [peekAt_of_corr hcl] at hb
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hnonempty : s.flowStack.toList.reverse ≠ [] := by
    have hh := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    intro he
    simp [he,hf] at hh
  rcases tape_seek hTape hnonempty hland hhead hb' with ⟨_,_,_,hempty,_,_⟩ | ⟨r,nextLive,nextEx,hu,hpiece,hblank,hmark,hrest,hdelta,hex⟩
  · have hh := congrArg (fun a : SurfPos => a.chars.head?) hempty
    simp [skipSep,skip,hhead] at hh
  · have hprev := (hrole.resolve_left hnonempty).trans hu
    have hprep := (role_prepare_preserves hf (hreal hnonempty) hp).trans hprev
    have hpf : p.inFlow = true := by
      unfold ScannerState.inFlow at *
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
    have hstack : agrees p s.flowStack.toList.reverse := by
      unfold agrees
      rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
    have had := adOf_flow_prep path hf hp
    obtain ⟨t,hd,hcorr,hstk,hnrole,hrreal⟩ := question_receipt hcl hpiece hpf hprep hblank hstack
    have hdp : p.directivesPresent = false := by
      rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact prefix_flow_no_directives path hf
    have hmarker : p.col = 0 → atDocumentStart p = false ∧ atDocumentEnd p = false := by
      intro hz
      have hzero : p.peekAt? 0 = p.peek? := rfl
      simp [atDocumentStart,atDocumentEnd,hzero,hpk]
    have hstruct := inside_structural_none hpf hfloor hmarker (c:='?') (by decide)
    have hfa := flow_other_none (s:=p) (Or.inl rfl)
      (role_adjacency_start (by rw [hprep]; exact Or.inr (Or.inl rfl)))
    have hrecipe : Recipe s (some t) :=
      .indicator hp (inside_landing_guards _ _ hf) hstruct
        (inside_content_guards _ hpf hdp) (by simpa [had] using hfa) (by simpa [had] using hd)
    have hpSync := prep_sync path hphase (fun _ => hreal hnonempty) hp
    have hkeyMark : keyMark p.tokens p.simpleKey = false := by
      have hh := hpSync.active hpf
      rw [hmark] at hh
      exact (Option.some.inj hh).symm
    have hscan : scanKey p = .ok t := by
      rcases question_candidates hcl hpiece hpf hblank with ⟨h1,h2⟩
      have h3 := role_question_predecessor hprep
      simp [scanNextToken_dispatchBlockIndicators,bind,Except.bind,pure,Except.pure,h1,h2,h3] at hd
      split at hd <;> simp_all
    have htSync := flow_question_sync hpSync hpf hkeyMark hscan
    have halen : s.flowStack.toList.reverse.length = s.flowLevel := by
      have h := agreesSize hstack (FlowSync_preprocess s p '?' hp hsync)
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp] at h
      exact h.symm
    have hd' := hdelta
    rw [halen] at hd'
    have hallowed := (hfresh hf hprev).1
    have hbound : ∀ n ∈ nextLive, n.depth < s.flowLevel := by
      intro n hn
      have hle := (hrest.erase.erase.live_bounds n hn).2.2.1
      have hmem := no_new_at_indicator hd' (fun he => key_head_no_question he hhead hb') n hn
      have hne : n.depth ≠ s.flowLevel := by
        intro he
        have hh := hAlign.ledger.held n.start (hAlign.active n hmem he)
        have hf' := hh.1.2.2.1
        rw [hallowed] at hf'
        contradiction
      omega
    have hpLevel := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp
    have ha := aligned_reset hAlign hd' hbound
      ((scanKey_preserves_flowLevel _ _ hscan).trans hpLevel)
      ((scanKey_preserves_simpleKeyStack _ _ hscan).trans (preprocess_preserves_simpleKeyStack _ _ _ hp))
      ((scanKey_preserves_explicitKeyStack _ _ hscan).trans (preprocess_preserves_explicitKeyStack _ _ _ hp))
      ((prefix_input (.step path hrecipe.run)).trans (prefix_input path).symm)
    have hex' := hex
    rw [halen] at hex'
    have heAligned := L4YAML.Tests.Guards.GrammarExplicitOriginAlignment.aligned_question hExplicit hex' hp hscan
    refine ⟨t,hrecipe,?_,r,col,.mid,v,ps,nextLive,nextEx,ks,none,?_,Or.inr hnrole,?_,htSync,ha,heAligned,fun _ => hrreal,?_⟩
    · exact ⟨landing,r,hcl,hpiece,hcorr,
        L4YAML.Proofs.FlowIndentStable.dispatchBlockIndicators_preserves_indents hpf hd⟩
    · rw [surf_of_corr (prefix_input (.step path hrecipe.run)) hcorr]
    · rw [hstk]; exact hrest
    · intro _ he; rw [hnrole] at he; contradiction



#print axioms accept_owned_question
end L4YAML.Tests.Guards.GrammarOwnedQuestionAccept
