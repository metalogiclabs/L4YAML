import ReturnInduction
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can Demand Need OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarOwnedDispatch (Indicator)
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.ReturnInduction
namespace L4YAML.Tests.Guards.ReturnPlain

lemma no_hash {s p t : ScannerState} (hp : scanNextToken_preprocess s=.ok (some (p,'#')))
    (hn : scanNextToken s=.ok (some t)) : False := by
  obtain ⟨p',c',hp',h⟩ := step_kind hn
  rw [hp] at hp'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hp'))
  rcases h with ⟨he,_⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
  · cases he
  · have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '#' hp
    have h0 : p.peekAt? 0=p.peek? := rfl
    simp [MarkerStep,atDocumentStart,atDocumentEnd,h0,hpk] at hm
  · rcases GrammarTapeCoreFrontier.flow_dispatch_chars hf with (h|h|h|h)|h <;> cases h
  · rcases IndicatorStep.char hi with h|h|h <;> cases h
  · have hd : scanNextToken_dispatchContent (adOf p) '#'=.ok t := hc.2.2
    simp [scanNextToken_dispatchContent,canStartPlainScalarBool,isIndicatorBool] at hd

lemma ordinary {s p : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr p q)
    (h : GLit ':' q r) (hf : OrdinaryColonFollow r.chars) : Indicator s p ':' := by
  refine .inr (.inl ⟨rfl,.inl ?_⟩)
  rw [peekAt_of_corr hc]
  cases h with
  | mk rest k =>
    have hcf := hf.1
    cases rest with
    | nil => rfl
    | cons x xs =>
      simp only [ColonFollow] at hcf
      rcases hcf with rfl | rfl | rfl | rfl | hi
      · rfl
      · rfl
      · rfl
      · rfl
      · simp [(isFlowIndicator_iff x).mpr hi]

lemma question {s p : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr p q)
    (h : GLit '?' q r) (hf : blankHead r.chars=true) : Indicator s p '?' := by
  refine .inr (.inr ⟨rfl,?_⟩)
  rw [peekAt_of_corr hc]
  cases h with
  | mk rest k =>
    cases rest with
    | nil => rfl
    | cons x xs =>
      simp [blankHead, or_assoc] at hf
      rcases hf with rfl|rfl|rfl|rfl <;> rfl

lemma only_plain {s p : ScannerState} {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    {c : Char} (h : Significant q r a b u v ps rs) (hf : a ≠ [])
    (hl : nativeRole s=u) (hp : ScannerSurfCorr p q)
    (hc : q.chars.head?=some c) (hi : ¬ Indicator s p c) (hq : ¬ QuoteChar c)
    (hm : ¬ ReturnProperty.Head c) :
    a=b ∧ ps=rs ∧ v=.yaml ∧ Can true .starter u ∧
      ∃ n ctx, FlowCtx ctx ∧ SNsPlain n ctx q r ∧ FStop n ctx r := by
  have hflow : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral h hn hphase hne _ =>
    rw [hflow] at h hn hphase
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ | dash _ => simp [Need] at hn
    | @plain n ctx _ _ hg hctx hg' =>
      cases hphase
      exact ⟨rfl,rfl,rfl,hn,n,ctx,(by cases ctx <;> first | contradiction | simp [FlowCtx]),
        hg,hg' hctx.symm⟩
    | quotedSingle h _ _ =>
      have hh : q.chars.head?=some '\'' := by cases h with | mk _ _ _ ho _ _ => cases ho; rfl
      exact (hq (.inr (Option.some.inj (hc.symm.trans hh)))).elim
    | quotedDouble h _ =>
      have hh : q.chars.head?=some '"' := by cases h with | mk _ _ _ ho _ _ => cases ho; rfl
      exact (hq (.inl (Option.some.inj (hc.symm.trans hh)))).elim
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hc; subst c; exact (hm (.inr (.inl rfl))).elim
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hc; subst c; exact (hm (.inl rfl)).elim
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hc; subst c; exact (hm (.inr (.inr rfl))).elim
    | question h hblank =>
      have hx : c='?' := Option.some.inj (hc.symm.trans (by cases h; rfl))
      subst c
      exact (hi (question hp h (hblank.resolve_left (by decide)))).elim
    | colon h ho =>
      have hx : c=':' := Option.some.inj (hc.symm.trans (by cases h; rfl))
      subst c
      exact (hi (ordinary hp h (ho.resolve_left (by decide)))).elim
    | gluedColon h =>
      have hx : c=':' := Option.some.inj (hc.symm.trans (by cases h; rfl))
      subst c
      exact (hi (.inr (.inl ⟨rfl,.inr (hl.trans hn.2)⟩))).elim
    | comma h =>
      cases h; simp at hc; subst c
      exact (hi (.inl (by simp [GrammarRoleFlowSeek.FlowChar]))).elim
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ =>
    cases h <;> simp at hc <;> subst c <;> exact (hi (.inl (by simp [GrammarRoleFlowSeek.FlowChar]))).elim

def Span (i : String) (s p : ScannerState) (c : Char) (e : SurfPos) : Prop :=
  ∃ (src : UntilSourceStep i s p c e) (n : Nat) (ctx : YamlContext),
    src.nextStack=s.flowStack.toList.reverse ∧ src.nextPhase=src.phase ∧
    src.after=.yaml ∧ Can true .starter src.before ∧ FlowCtx ctx ∧
    SNsPlain n ctx src.landing src.finish ∧ FStop n ctx src.finish

lemma residual {i : String} {s p t : ScannerState} {c : Char} (hb : BreakAt i s p t c) :
    (s.flowLevel=0 ∧ (c='[' ∨ c='{') ∧ ¬ ReturnEntry.Window i s) ∨
    ∃ e, s.inFlow=true ∧ OwnedUntil i s e ∧ Span i s p c e ∧ ¬ Selected i s p c e := by
  obtain ⟨path,hp,hn,_,loss⟩ := hb
  cases loss with
  | enter hz hc hw => exact .inl ⟨hz,hc,hw⟩
  | inside e hf ht hi hq hm hs =>
    have hh : c ≠ '#' := by intro he; subst c; exact no_hash hp hn
    obtain ⟨src⟩ := owned_source_step_until path ht hf hp hh
    have hne : s.flowStack.toList.reverse ≠ [] := by
      intro he
      have hfa := GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse)
        rfl (FlowEofLeaf.prefix_keys path).1
      simp [he,hf] at hfa
    obtain ⟨ha,hps,hy,hcan,n,ctx,hctx,hg,hstop⟩ :=
      only_plain src.fragment hne (src.role.resolve_left hne) src.corr src.byte hi hq hm
    exact .inr ⟨e,hf,ht,⟨src,n,ctx,ha.symm,hps.symm,hy,hcan,hctx,hg,hstop⟩,hs⟩

#print axioms residual
end L4YAML.Tests.Guards.ReturnPlain
