import OwedAliasPaid
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.OwedAliasFlowFacts

def TailFacts (s : ScannerState) : Prop :=
  ∃ L t, s.tokens.toList = L ++ [t] ∧ isReal t = true ∧
    (entryOpen t.val = true → s.simpleKeyAllowed = true ∧ s.explicitKeyLine = none)

lemma tail_of_vals {s : ScannerState} {L : List YamlToken} {v : YamlToken}
    (h : vals s = L ++ [v]) (hn : v ≠ .placeholder ∧ v ≠ .blockEnd)
    (he : entryOpen v = true → s.simpleKeyAllowed = true ∧ s.explicitKeyLine = none) : TailFacts s := by
  obtain ⟨a,b,ht,ha,hb⟩ := List.map_eq_append_iff.mp h
  obtain ⟨t,ht',hev⟩ := List.map_eq_singleton_iff.mp hb
  exact ⟨a,t,by rw [ht,ht'],by simp [isReal,hev,hn.1,hn.2],hev ▸ he⟩

lemma tail_of_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (hdp : s.directivesPresent = false) : TailFacts s := by
  cases path with
  | seed =>
    obtain ⟨v,hv,hval,_⟩ := L4YAML.Tests.Guards.PositionalStepProofs.seed_tokens i
    exact ⟨[],v,by simp [hv],by simp [isReal,hval],by simp [hval,entryOpen]⟩
  | @step s q path hstep =>
    obtain ⟨p,c,hpre,hk⟩ := step_kind hstep
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp; cases hdp
    · rcases hm with ⟨-,rfl⟩ | ⟨-,he⟩
      · obtain ⟨E,t,ht,_,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens p
        exact ⟨p.tokens.toList ++ E,t,by simpa [List.append_assoc] using ht,by simp [isReal,hv],by simp [entryOpen,hv]⟩
      · obtain ⟨E,t,ht,_,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens p _ he
        exact ⟨p.tokens.toList ++ E,t,by simpa [List.append_assoc] using ht,by simp [isReal,hv],by simp [entryOpen,hv]⟩
    · rcases flow_elim hf with h1 | h1 | h1 | h1 | h1
      · obtain ⟨l,hl⟩ := arm_last (a := .seqStart) (c := c) h1 rfl
        exact tail_of_vals hl (by decide) (fun _ => by obtain rfl := h1; simp [scanFlowSequenceStart])
      · exact tail_of_vals (h1 ▸ scanFlowSequenceEnd_vals _) (by decide) (fun h => by cases h)
      · obtain ⟨l,hl⟩ := arm_last (a := .mapStart) (c := c) h1 rfl
        exact tail_of_vals hl (by decide) (fun _ => by obtain rfl := h1; simp [scanFlowMappingStart])
      · exact tail_of_vals (h1 ▸ scanFlowMappingEnd_vals _) (by decide) (fun h => by cases h)
      · obtain ⟨l,hl⟩ := arm_last (a := .flowEntry) (c := c) h1 rfl
        exact tail_of_vals hl (by decide) (fun _ => by rw [scanFlowEntry_shape h1]; exact ⟨rfl,rfl⟩)
    · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with h1 | h1 | h1
      · obtain ⟨l,hl⟩ := arm_last (a := .blockEntry) h1 rfl
        exact tail_of_vals hl (by decide) (fun h => by cases h)
      · obtain ⟨l,hl⟩ := arm_last (a := .key) h1 rfl
        exact tail_of_vals hl (by decide) (fun h => by cases h)
      · obtain ⟨l,hl⟩ := arm_last (a := .value) h1 rfl
        exact tail_of_vals hl (by decide) (fun h => by cases h)
    · obtain ⟨v,hv,ht⟩ := dispatchContent_tokens_push_node hc
      exact ⟨(adOf p).tokens.toList,⟨(adOf p).currentPos,v,(adOf p).currentPos⟩,by simp [ht],
        by cases v <;> simp_all [YamlToken.isNodeBody,YamlToken.isNodeProperty,isReal],
        by cases v <;> simp_all [YamlToken.isNodeBody,YamlToken.isNodeProperty,entryOpen]⟩

lemma flow_explicit_append {i : String} {s q : ScannerState} {t : Positioned YamlToken} {n : String}
    (ht : t.val = .alias n) (hr : realToks q = t :: realToks s) :
    flowExplicitOpen i q = flowExplicitOpen i s := by
  unfold flowExplicitOpen
  rw [hr]
  simp only [entryToks,ht]
  have hn : (YamlToken.alias n == .value) = false := rfl
  cases h : entryToks (realToks s) 0 <;> simp [ht,hn]

lemma flow_alias_saved {s p q : ScannerState} (hf : 0 < s.flowLevel)
    (hpre : scanNextToken_preprocess s = .ok (some (p,'*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok q)
    (ha : s.simpleKeyAllowed = true) (he : s.explicitKeyLine = none) : keyOk q = true := by
  obtain ⟨u,hu,hp⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hf hpre
  have huA := L4YAML.Proofs.FlowSync.skipToContent_simpleKeyAllowed_mono s u ha hu
  have huE := L4YAML.Proofs.EntryBoundaryLayout.skipToContent_preserves_explicitKeyLine s u hu
  have hsave : p.simpleKey.possible = true ∧ p.simpleKey.pos.line = p.line := by
    rw [hp]; rw [he] at huE
    unfold saveSimpleKey
    simp [huA,huE,ScannerState.emit,ScannerState.currentPos]
  have hadK : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hadL : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  have hpk := preprocess_peek_eq s p '*' hpre
  have hpeek : (adOf p).peek? = some '*' := by unfold adOf; split <;> exact hpk
  have hline := (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_alias_line_nic hpeek hc).1
  rw [hadL] at hline
  rw [keyOk,(dispatchContent_alias_simpleKey hc).1,hadK,hline]
  simp [hsave.1,hsave.2]

theorem alias_flow_step : AliasFlowStep := by
  intro i s p q ⟨path,hstep,hpre,hc⟩ hf
  have hpos : 0 < s.flowLevel := by omega
  have hdp := star_no_directive hstep hpre hc
  have hds : s.directivesPresent = false := by rwa [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent s p '*' hpre]
  obtain ⟨L,v,hL,hv,hEntry⟩ := tail_of_prefix path hds
  have hLast : (realToks s).head? = some v := by simp [realToks,hL,hv]
  have hvph : v.val ≠ .placeholder := by intro he; simp [isReal,he] at hv
  have hArr : s.tokens = L.toArray.push v := by apply Array.toList_inj.mp; simpa using hL
  have hLastR : lastRealTokenVal? p.tokens = some v.val := by
    rw [preprocess_preserves_lastRealTokenVal_inFlow _ _ _ hpos (lastReal_of_prefix path hds) hpre,hArr]
    exact lastRealTokenVal_push hvph
  have hadT : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadF : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  have hadI : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
  have hadS : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
  have hadP : (adOf p).currentPos = p.currentPos := by unfold adOf; split <;> rfl
  have hfP := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre
  have hflow : (adOf p).inFlow = true := by simp [ScannerState.inFlow,hadF,hfP,hpos]
  have hnprop := lastTokenIsNodeProperty_false_of_dispatch hc
  have hn : v.val.isNodeProperty = false := by
    simp only [lastTokenIsNodeProperty,hflow,hadT,hLastR,Bool.true_and,Bool.or_eq_false_iff] at hnprop
    exact hnprop.1
  obtain ⟨l,hl,hl'⟩ := toks_preprocess_flow hpos hpre
  obtain ⟨name,hname⟩ := alias_token hc
  let t : Positioned YamlToken := ⟨p.currentPos,.alias name,p.currentPos⟩
  have ht : q.tokens.toList = s.tokens.toList ++ (l ++ [t]) := by rw [hname,Array.toList_push,hadT,hadP,hl,List.append_assoc]
  have hstar := star_at path hpre
  have hch : charAt i p.offset ≠ some '?' := by
    have h3 : charAt i p.offset = (surf i p).chars.head? := rfl
    rw [h3,surf_preprocess path hpre,hstar]; decide
  have hM : Marks i (l ++ [t]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨ha,hb⟩ := hl' x hx
      rw [ha,hb]; exact ⟨by decide,by decide,by decide,hch⟩
    · obtain rfl := List.mem_singleton.mp hx
      exact ⟨by simp [t],by simp [t],by simp [t],hch⟩
  have hReal : realToks q = t :: realToks s := by
    have he : l.reverse.filter isReal = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; rw [isReal,(hl' x (by simpa using hx)).1]; decide
    simp only [realToks,ht,List.reverse_append,List.filter_append,List.reverse_singleton,he]
    rfl
  have hind : q.indents = s.indents :=
    (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hc).trans
      (hadI.trans (L4YAML.Proofs.FlowIndentStable.preprocess_indents_of_inFlow
        (by simp [ScannerState.inFlow,hpos]) hpre))
  have hst : q.flowStack = s.flowStack :=
    (L4YAML.Proofs.ScannerFlowStack.dispatchContent_preserves_flowStack _ _ _ hc).trans
      (hadS.trans (L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hpre))
  have hfl : q.flowLevel ≠ 0 := by
    rw [dispatchContent_preserves_flowLevel _ _ _ hc,hadF,hfP]; exact hf
  have hfs : flowStart q = flowStart s := flowStart_append hReal rfl fun h0 => by
    have h1 := outer_of_stack s.tokens.toList (by simpa [realToks,List.filter_reverse] using h0)
    obtain ⟨h2,h3⟩ := L4YAML.Proofs.FlowReplay.flowReplay_of_prefix path
    rw [L4YAML.Proofs.FlowReplay.flowReplay,←Array.foldl_toList,h1] at h2
    have : s.flowStack.size = 0 := by simpa using congrArg List.length h2
    omega
  have hal : SCNsAliasNode (skipSep (surf i s)) (surf i q) := by
    obtain ⟨sp,hcorr⟩ := corr_of_prefix path
    have hi := input_of_prefix path
    obtain ⟨-, -, sp_prep, -, -, -, hcp, -⟩ := preprocess_some_ssl_comments_anyCol s sp p '*' hcorr hpre
    have hca : L4YAML.Proofs.CouplingBridge.ScannerSurfCorr (adOf p) sp_prep := corr_of_allowDirectives_update hcp
    have hpk := preprocess_peek_eq s p '*' hpre
    obtain ⟨sp',hal,_,hc'⟩ := dispatchContent_aliasNode_prod (adOf p) sp_prep hca
      (by unfold adOf; split <;> exact hpk) hc
    rw [← surf_preprocess path hpre,surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans hi) hcp,
      surf_of_corr (input_of_prefix (path.step hstep)) hc']
    exact hal
  refine ⟨by simp [lastIs,hLast,hn],hfl,hst,levels_append ht hind hM,hfs,
    by simp [lastIs,hReal,t,isAlias],flow_explicit_append (n:=name) rfl hReal,
    fun w => (explicit_append ht hM w).2,hal,?_⟩
  intro he
  have he' : entryOpen v.val = true := by simpa [lastIs,hLast] using he
  exact flow_alias_saved hpos hpre hc (hEntry he').1 (hEntry he').2

#print axioms tail_of_prefix
#print axioms alias_flow_step
end L4YAML.Tests.Guards.OwedAliasFlowFacts
