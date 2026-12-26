import ReturnQuote
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarOwnedContentUntil L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can Demand Need)
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarOwnedColonTape (QuestionHead)
namespace L4YAML.Tests.Guards.ReturnProperty

def Head (c : Char) := c='&' ∨ c='!' ∨ c='*'

inductive Reading : Char → SurfPos → SurfPos → Role → Prop where
  | anchor {q r} : SCNsAnchorProperty q r → Reading '&' q r .mid
  | tag {q r} : SCNsTagProperty q r → TagStop r → Reading '!' q r .mid
  | alias {q r} : SCNsAliasNode q r → Reading '*' q r .yaml

lemma read_property {q r : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Significant q r a b u v ps rs) (hf : a ≠ [])
    (hc : q.chars.head?=some c) (hchar : Head c) :
    a=b ∧ ps=rs ∧ Can true .starter u ∧ Reading c q r v := by
  have hflow : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral h hn hp hne hout =>
    rw [hflow] at hn hp
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ | dash _ => simp [Need] at hn
    | plain h _ _ =>
      obtain ⟨_,ht,_⟩ := plain_steps h
      cases ht with
      | nonIndicator ch rest col _ hi =>
        simp at hc; subst c
        rcases hchar with rfl|rfl|rfl <;> exact False.elim (hi (by decide))
      | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => rcases hchar with rfl|rfl|rfl <;> simp at hc
    | quotedSingle h _ _ =>
      have hh : q.chars.head?=some '\'' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
      rw [hh] at hc; cases hc; rcases hchar with h|h|h <;> cases h
    | quotedDouble h _ =>
      have hh : q.chars.head?=some '"' := by cases h with | mk _ _ _ hl _ => cases hl; rfl
      rw [hh] at hc; cases hc; rcases hchar with h|h|h <;> cases h
    | tag h ht =>
      obtain ⟨_,_,rfl⟩ := tag_head h
      simp at hc; subst c; cases hp; exact ⟨rfl,rfl,hn,.tag h ht⟩
    | anchor h =>
      obtain ⟨_,_,rfl⟩ := anchor_head h
      simp at hc; subst c; cases hp; exact ⟨rfl,rfl,hn,.anchor h⟩
    | alias h _ =>
      obtain ⟨_,_,rfl⟩ := alias_head h
      simp at hc; subst c; cases hp; exact ⟨rfl,rfl,hn,.alias h⟩
    | question h _ | colon h _ | gluedColon h | comma h => cases h <;> rcases hchar with rfl|rfl|rfl <;> simp at hc
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ =>
    cases h <;> rcases hchar with rfl|rfl|rfl <;> simp at hc

lemma alias_tokens {s t : ScannerState} (hd : scanNextToken_dispatchContent s '*'=.ok t) :
    ∃ name, t.tokens = s.tokens.push ⟨s.currentPos,.alias name,s.currentPos⟩ := by
  unfold scanNextToken_dispatchContent at hd
  simp only [bind, Except.bind, pure, Except.pure] at hd
  simp at hd
  split at hd
  · cases hd
  · split at hd
    · cases hd
    · split at hd
      · cases hd
      · rename_i u hu
        split at hd
        · cases hd
        · simp at hd
          subst t
          exact L4YAML.Proofs.StreamAccum.scanAnchorOrAlias_tokens hu

lemma receipt {s t : ScannerState} {q r : SurfPos} {c : Char} {v : Role}
    (h : Reading c q r v) (hc : ScannerSurfCorr s q) (hpk : s.peek?=some c)
    (hd : scanNextToken_dispatchContent s c=.ok t) :
    ScannerSurfCorr t r ∧ nativeRole t=v ∧ LastTokenReal t.tokens ∧ v ≠ .fresh := by
  cases h with
  | anchor h =>
    obtain ⟨_,he⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchor_tokens hd
    refine ⟨(GrammarTapeAnchor.dispatch_anchor_receipt h hc hpk hd).1,?_⟩
    unfold nativeRole
    rw [he,lastRealTokenVal_push (by simp)]
    exact ⟨rfl,lastTokenReal_push (by simp),by decide⟩
  | tag h ht =>
    obtain ⟨_,_,he⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tag_tokens hd
    refine ⟨(GrammarTapeTag.dispatch_tag_receipt h ht hc hpk hd).1,?_⟩
    unfold nativeRole
    rw [he,lastRealTokenVal_push (by simp)]
    exact ⟨rfl,lastTokenReal_push (by simp),by decide⟩
  | alias h =>
    obtain ⟨_,he⟩ := alias_tokens hd
    refine ⟨(GrammarTapeAlias.dispatch_alias_receipt h hc hpk hd).1,?_⟩
    unfold nativeRole
    rw [he,lastRealTokenVal_push (by simp)]
    exact ⟨rfl,lastTokenReal_push (by simp),by decide⟩

lemma property_step {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (ht : OwnedUntil i s e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hq : Head c)
    (hn : scanNextToken s=.ok (some t)) : OwnedUntil i t e := by
  have hh : c ≠ '#' := by rcases hq with rfl|rfl|rfl <;> decide
  obtain ⟨src⟩ := owned_source_step_until path ht hf hp hh
  have hne : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have hh' := GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse)
      rfl (FlowEofLeaf.prefix_keys path).1
    simp [he,hf] at hh'
  obtain ⟨ha,hps,hcan,hlex⟩ := read_property src.fragment hne
    src.byte hq
  have hr := src.rest
  rw [←ha,←hps] at hr
  have hf' : p.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  have hprep := (role_prepare_preserves hf (src.real hf) hp).trans (src.role.resolve_left hne)
  have hcan' : Can p.inFlow .starter (nativeRole p) := by rwa [hf',hprep]
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hz : p.peekAt? 0=p.peek? := rfl
  have hm : p.col=0 → atDocumentStart p=false ∧ atDocumentEnd p=false := by
    intro _; rcases hq with rfl|rfl|rfl <;> simp [atDocumentStart,atDocumentEnd,hz,hpk]
  have hdir : c ≠ '%' := by rcases hq with rfl|rfl|rfl <;> decide
  have hflow : scanNextToken_dispatchFlowIndicators p c=.ok none := by
    rcases hq with rfl|rfl|rfl <;> simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,role_adjacency_start hcan']
  have hblock : scanNextToken_dispatchBlockIndicators p c=.ok none := by
    rcases hq with rfl|rfl|rfl <;> simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure]
  have hd : scanNextToken_dispatchContent p c = .ok t := by
    have had := GrammarAlignedEntryPhase.adOf_flow_prep path hf hp
    rcases hq with rfl|rfl|rfl
    · simpa only [had] using GrammarTapeAnchor.native_anchor_dispatch hp hn
    · simpa only [had] using GrammarTapeTag.native_tag_dispatch hp hn
    · simpa only [had] using GrammarTapeAlias.native_alias_dispatch hp hn
  have hnot : ¬ QuestionHead src.landing := by
    intro h
    have hx := Option.some.inj (src.byte.symm.trans h.1)
    rcases hq with rfl|rfl|rfl <;> cases hx
  obtain ⟨hc,hout,hlast,hfresh⟩ := receipt hlex src.corr hpk hd
  exact (replay_owned_content_until path hf hp src.corr (ReturnQuote.passed_floor hf hp hn)
    src.role src.phaseSync src.align src.explicitAlign (src.real hf) (src.fresh hf)
    hr src.delta src.explicitDelta hm hdir hflow hblock hd hc rfl hout hlast hfresh hnot).2

#print axioms property_step
end L4YAML.Tests.Guards.ReturnProperty
