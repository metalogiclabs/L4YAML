import GrammarSpanColonAccept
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
open L4YAML.Tests.Guards.GrammarKeySpanTape
open L4YAML.Tests.Guards.GrammarKeySpanCut (KeySpanCut)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarSpanQuestionAccept

lemma fragment_seek {s m q : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Fragment s m a b u v ps rs) (hf : a ≠ []) (hq : skipSep s=q)
    (hc : q.chars.head? = some '?') (hb : q.chars[1]?.all isBlankBool = true) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep m=q) ∨
    (a=b ∧ ps=rs ∧ u=.fresh ∧ v=.mid ∧ GLit '?' q m ∧ blankHead m.chars=true ∧ ps.head?=some false) := by
  have he : (skipSep s).chars.head? = some '?' := hq ▸ hc
  have hflow : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral h hn hp =>
    rcases read_seek_question h hn hq hc hb with ⟨hs,hact⟩ | ⟨rfl,hl,hblank⟩
    · rcases hact with rfl | hm
      · cases hp
        exact .inl ⟨rfl,rfl,RoleRel.rfl' _ _,hs⟩
      · simp [hflow] at hm
    · simp [Need,hflow] at hn
      simp [hflow] at hblank
      simp [PhaseAction,hflow] at hp
      obtain ⟨h1,h2⟩ := hp
      simp [h1,h2,hn,hblank]
      exact .inr ⟨rfl,hl⟩
  | seqOpen h _ => cases h; simp [skipSep,skip] at he
  | seqClose h _ => cases h; simp [skipSep,skip] at he
  | mapOpen h _ => cases h; simp [skipSep,skip] at he
  | mapClose h _ => cases h; simp [skipSep,skip] at he

theorem tape_seek {s f q : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Tape s f a b u v ps rs) (hf : a ≠ []) (hq : skipSep s=q)
    (hc : q.chars.head? = some '?') (hb : q.chars[1]?.all isBlankBool = true) :
    (a=b ∧ ps=rs ∧ RoleRel a u v ∧ skipSep f=q) ∨
    ∃ r, u=.fresh ∧ GLit '?' q r ∧ blankHead r.chars=true ∧ ps.head?=some false ∧
      Tape r f a b .mid v ps rs := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,Or.inr rfl,hq⟩
  | atom h =>
    rcases fragment_seek h hf hq hc hb with h0 | ⟨rfl,rfl,rfl,rfl,hl,hblank,hp⟩
    · exact .inl h0
    · exact .inr ⟨_,rfl,hl,hblank,hp,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hf hq with ⟨rfl,rfl,hrole,hskip⟩ | ⟨r,hu,hlit,hblank,hp,ht⟩
    · rcases ih2 hf hskip with ⟨rfl,rfl,hr',hf'⟩ | ⟨r,hu,hlit,hblank,hp,ht⟩
      · exact .inl ⟨rfl,rfl,hrole.trans hr',hf'⟩
      · exact .inr ⟨r,(hrole.resolve_left hf).trans hu,hlit,hblank,hp,ht⟩
    · exact .inr ⟨r,hu,hlit,hblank,hp,.append ht hr⟩
  | @keySpan origin s k f a b u v w ps qs rs started hstart hhead hspan hline hcol hl hr ih1 ih2 =>
    rcases ih1 hf hq with ⟨rfl,rfl,hrole,hskip⟩ | ⟨r,hu,hlit,hblank,hp,ht⟩
    · have he : skipSep k = k := by cases hcol; simp [skipSep,skip]
      rw [he] at hskip
      have hh : k.chars.head? = some '?' := hskip ▸ hc
      cases hcol
      simp at hh
    · exact .inr ⟨r,hu,hlit,hblank,hp,.keySpan true (by simp) hhead hspan hline hcol ht hr⟩

theorem accept_span_question {i : String} {s p : ScannerState}
    (path : ScanPrefix i s) (ht : KeySpanCut i s) (hf : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,'?')))
    (hb : (p.peekAt? 1).all isBlankBool = true)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent)) :
    ∃ t, Recipe s (some t) ∧ KeySpanCut i t := by
  obtain ⟨q,col,u,v,ps,hq,hrole,hTape,hphase,hreal⟩ := ht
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
  rcases tape_seek hTape hnonempty hland hhead hb' with ⟨_,_,_,hempty⟩ | ⟨r,hu,hpiece,hblank,hmark,hrest⟩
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
    refine ⟨t,hrecipe,r,col,.mid,v,ps,?_,Or.inr hnrole,?_,htSync,fun _ => hrreal⟩
    · rw [surf_of_corr (prefix_input (.step path hrecipe.run)) hcorr]
    · rw [hstk]; exact hrest

#print axioms accept_span_question
end L4YAML.Tests.Guards.GrammarSpanQuestionAccept
