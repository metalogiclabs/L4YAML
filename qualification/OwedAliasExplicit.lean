import OwedAliasOne
import Tests.Guards.Proofs.OwedFlowOpen
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.OwedAliasFlowFacts
open L4YAML.Tests.Guards.OwedStepSplit
namespace L4YAML.Tests.Guards.OwedAliasExplicit

lemma question_predecessor {p q : ScannerState}
    (hc : scanNextToken_dispatchBlockIndicators p '?' = .ok (some q)) :
    flowKeyPredecessorOk p = true := by
  unfold scanNextToken_dispatchBlockIndicators at hc
  simp only [Bind.bind,Except.bind,Pure.pure,Except.pure,
    show (('?' : Char) == '-') = false from by decide,Bool.false_and,
    show (('?' : Char) == '?') = true from by decide,Bool.true_and,
    show (('?' : Char) == ':') = false from by decide,ite_false,Bool.false_eq_true,↓reduceIte] at hc
  split at hc
  · rename_i hh
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hh).1).2
  · cases hc

lemma flow_key_explicit {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (hf : s.flowLevel ≠ 0) (hk : lastIs s (· == .key) = true) :
    flowExplicitOpen i s = true := by
  have hdp : s.directivesPresent = false := by
    by_cases h : s.directivesPresent = true
    · exact (hf (L4YAML.Tests.Guards.OwedDirectiveShape.quiet_flow_zero path
        ((dirInv_of_prefix path).2.dpAD h))).elim
    · simpa using h
  obtain ⟨L,t,hL,hr,_⟩ := tail_of_prefix path hdp
  have hlast : (realToks s).head? = some t := by simp [realToks,hL,hr]
  have hkey : t.val = .key := by simpa [lastIs,hlast] using hk
  have hlastval : (vals s).getLast? = some .key := by simp [vals,toks,hL,hkey]
  have clash {v : YamlToken} {l : List YamlToken} (h : vals s = l ++ [v]) : v = .key := by
    rw [h] at hlastval; simpa using hlastval
  cases path with
  | seed => exact (hf (scanSeed_depth0 i).1).elim
  | @step r s path hstep =>
    obtain ⟨p,c,hpre,hk⟩ := step_kind hstep
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hflow⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp; cases hdp
    · rcases hm with ⟨-,rfl⟩ | ⟨-,he⟩
      · obtain ⟨E,t',ht,_,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens p
        have hval := clash (v:=t'.val) (l:= (p.tokens.toList ++ E).map (·.val)) (by simp [vals,toks,ht,List.map_append,List.append_assoc])
        rw [hv] at hval; cases hval
      · obtain ⟨E,t',ht,_,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens p _ he
        have hval := clash (v:=t'.val) (l:= (p.tokens.toList ++ E).map (·.val)) (by simp [vals,toks,ht,List.map_append,List.append_assoc])
        rw [hv] at hval; cases hval
    · rcases flow_elim hflow with h1 | h1 | h1 | h1 | h1
      · obtain ⟨l,hl⟩ := arm_last (a := .seqStart) (c := c) h1 rfl; cases clash hl
      · cases clash (h1 ▸ scanFlowSequenceEnd_vals _)
      · obtain ⟨l,hl⟩ := arm_last (a := .mapStart) (c := c) h1 rfl; cases clash hl
      · cases clash (h1 ▸ scanFlowMappingEnd_vals _)
      · obtain ⟨l,hl⟩ := arm_last (a := .flowEntry) (c := c) h1 rfl; cases clash hl
    · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with h1 | h1 | h1
      · obtain ⟨l,hl⟩ := arm_last (a := .blockEntry) h1 rfl; cases clash hl
      · obtain ⟨rfl,hscan⟩ := h1
        have hpf : p.inFlow = true := by
          have he := scanKey_preserves_flowLevel _ _ hscan
          have had : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
          rw [had] at he
          simp [ScannerState.inFlow,←he]; omega
        have hrf : r.flowLevel ≠ 0 := by
          have hfl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel r p _ hpre
          simp [ScannerState.inFlow,hfl] at hpf
          omega
        have hadflow : (adOf p).inFlow = true := by unfold adOf; split <;> exact hpf
        obtain ⟨v,hv,hvo⟩ := opensFlowEntry_of_flowKeyPredecessorOk hadflow (question_predecessor hb)
        have ht : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
        rw [ht] at hv
        have hrdp : r.directivesPresent = false := by
          by_cases h : r.directivesPresent = true
          · exact (hrf (L4YAML.Tests.Guards.OwedDirectiveShape.quiet_flow_zero path
              ((dirInv_of_prefix path).2.dpAD h))).elim
          · simpa using h
        obtain ⟨L',t',hL',hr',_⟩ := tail_of_prefix path hrdp
        have harr : r.tokens = L'.toArray.push t' := by apply Array.toList_inj.mp; simpa using hL'
        have hn : t'.val ≠ .placeholder := by intro h; simp [isReal,h] at hr'
        have he : lastRealTokenVal? p.tokens = some t'.val := by
          rw [preprocess_preserves_lastRealTokenVal_inFlow _ _ _ (by omega) (lastReal_of_prefix path hrdp) hpre,harr]
          exact lastRealTokenVal_push hn
        have heval : t'.val = v := Option.some.inj (he.symm.trans hv)
        have hempty : (entryToks (realToks r) 0).isEmpty = true := by
          have hrhead : realToks r = t'::L'.reverse.filter isReal := by simp [realToks,hL',hr']
          rw [hrhead]
          have hvo' : t'.val.opensFlowEntry = true := heval.symm ▸ hvo
          cases hv' : t'.val <;> simp [hv',YamlToken.opensFlowEntry] at hvo' <;> simp [entryToks,hv']
        have hresult := flowExplicitOpen_step (a:=.key) path hpre (⟨rfl,hscan⟩ : Arm.key.At p '?' s) (fun _ => hpf)
        simpa [openAfter,hempty] using hresult
      · obtain ⟨l,hl⟩ := arm_last (a := .value) h1 rfl; cases clash hl
    · obtain ⟨v,hv,ht⟩ := dispatchContent_tokens_push_node hc
      have he : v = .key := clash (v:=v) (l:=vals (adOf p)) (by simp [vals,toks,ht])
      rw [he] at hv; cases hv with
      | inl h => cases h
      | inr h => cases h

/-- The only remaining local distinction: the colon of the explicit alias
key cannot be followed immediately by a nonempty value node. The statement is
restricted to an actual alias step on a grammar member. -/
def ExplicitAliasNoAdjacent : Prop :=
  ∀ i s p q, (∃ ev, TraceOf i ev) → AliasStep i s p q → Owed i s →
    s.flowLevel ≠ 0 → lastIs s (· == .key) = true →
    ∀ n c u v ev, GLit ':' (skipSep (surf i q)) u →
      TFlowNode n c u v ev → False

lemma explicit_colon_from_sep {i : String} {q : ScannerState}
    {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} {name : String}
    (hn : (realToks q).head?.map (·.val) = some (.alias name))
    (hx : flowExplicitOpen i q = true)
    (ha : a = surf i q)
    (hno : ∀ (u v : SurfPos) ev, GLit ':' (skipSep a) u → TFlowNode n c u v ev → False)
    (h : FlowColonVal n c a b e) : (FlowEntry n c i q true).1 a b e ∧
      (FlowEntry n c i q false).1 a b e := by
  have hjson : jsonLast i q = false := by
    unfold jsonLast
    cases ht : (realToks q).head? with
    | none => simp [ht] at hn
    | some t =>
      rw [ht] at hn; simp only [Option.map_some,Option.some.injEq] at hn; simp [hn]
  have ho : TSeq (OSep n c) (TSeq (Lift (GLit ':'))
      (OptT (TSeq (Lift (SSeparate n c)) (TFlowNode n c)))) a b e := by
    cases h; rename_i hsep hrest
    cases hrest; rename_i hcolon hval
    have heq := gopt_sep_det hsep.1 (lit_sepStop hcolon.1 (by decide) (by decide) (by decide))
    refine .mk _ _ _ _ _ hsep (.mk _ _ _ _ _ hcolon ?_)
    cases hval with
    | left _ _ _ h => exact .left _ _ _ h
    | right _ _ _ h =>
      cases h; rename_i hsep2 hnode
      obtain ⟨hsep2,rfl⟩ := hsep2
      cases hsep2 with
      | none => exact (hno _ _ _ (heq ▸ hcolon.1) hnode).elim
      | some _ hs => exact .right _ _ _ (.mk _ _ _ [] _ ⟨hs,rfl⟩ hnode)
  constructor <;> simp only [FlowEntry,hn,finished,hx,Bool.not_true,Bool.and_false,
    Bool.false_and,↓reduceIte,hjson] <;> exact .right _ _ _ ho

lemma flowInner_alias_explicit_of_sep {n : Nat} {c : YamlContext} {i : String} {s q : ScannerState}
    {st : List Bool} {a b a' : SurfPos} {e : List Event} {name : String}
    (hv : (realToks s).head?.map (·.val) = some .key)
    (hn : (realToks q).head?.map (·.val) = some (.alias name))
    (hx : flowExplicitOpen i q = true) (ha : a' = surf i q)
    (hs : (skipSep a).chars.head? = some '*') (hal : SCNsAliasNode (skipSep a) a')
    (hno : ∀ u v ev, GLit ':' (skipSep a') u → TFlowNode n c u v ev → False)
    (h : FlowInner n c i s st a b e) : ∃ e', FlowInner n c i q st a' b e' := by
  cases st with
  | nil => exact h.elim
  | cons top rest =>
    cases h; rename_i m e₁ e₂ hh ho
    suffices H : ∃ e', TAlt (TSeq (FlowEntry n c i q top).1 (FlowTail n c top))
        (FlowEntry n c i q top).2 a' m e' from ⟨_,.mk _ m _ _ _ H.choose_spec ho⟩
    cases hh with
    | right _ _ _ h => simp only [FlowEntry,hv,finished] at h; exact h.elim
    | left _ _ _ h =>
      cases h; rename_i mid ev₁ ev₂ hentry htail
      simp only [FlowEntry,hv,finished,↓reduceIte] at hentry
      cases hentry with
      | left _ _ _ h => obtain ⟨rfl,rfl⟩ := h; exact (L4YAML.Tests.Guards.OwedAliasValueRead.flowTail_not_star hs htail).elim
      | right _ _ _ h =>
        cases h with
        | right _ _ _ h =>
          exact (L4YAML.Tests.Guards.OwedAliasFlowRead.full_colon_not_star hs h).elim
        | left _ _ _ h =>
          cases h; rename_i hsep hnodeColon
          cases hnodeColon; rename_i hnode hcolon
          have hstart := gopt_sep_det hsep.1 (node_sepStop hnode)
          have hend := alias_det (hstart ▸ hal) (alias_of_node hnode (hstart ▸ hs))
          subst hend
          have hr : ∃ e, (FlowEntry n c i q top).1 a' mid e := by
            cases hcolon with
            | left _ _ _ h =>
              obtain ⟨rfl,rfl⟩ := h
              refine ⟨[],?_⟩
              simp only [FlowEntry,hn,finished,↓reduceIte]
              exact .left _ _ _ ⟨rfl,rfl⟩
            | right _ _ _ h =>
              exact ⟨_,by cases top
                          · exact (explicit_colon_from_sep hn hx ha hno h).2
                          · exact (explicit_colon_from_sep hn hx ha hno h).1⟩
          obtain ⟨e,he⟩ := hr
          exact ⟨_,.left _ _ _ (.mk _ _ _ _ _ he htail)⟩

theorem alias_flow_explicit_of_noAdjacent (hnA : ExplicitAliasNoAdjacent) : AliasFlowExplicit := by
  intro i s p q hm hstep hO hf hk
  have hc := hO.here
  have hs := star_at hstep.1 hstep.2.2.1
  have hF := alias_flow_step i s p q hstep hf
  have hx := flow_key_explicit hstep.1 hf hk
  obtain ⟨_,hf',hst,hL,hstart,hAlias,hE,hEx,hal,_⟩ := hF
  have hx' : flowExplicitOpen i q = true := hE.trans hx
  have hv : (realToks s).head?.map (·.val) = some .key := by
    unfold lastIs at hk
    cases h : (realToks s).head? with
    | none => simp [h] at hk
    | some t => simpa [h] using hk
  have hq : ∃ name, (realToks q).head?.map (·.val) = some (.alias name) := by
    unfold lastIs at hAlias
    cases h : (realToks q).head? with
    | none => simp [h] at hAlias
    | some a => cases ht : a.val <;> simp_all [isAlias]
  obtain ⟨name,hname⟩ := hq
  obtain ⟨fin,ev,hC,hfin⟩ := hc
  cases hC; rename_i m e₁ e₂ hH hT
  have hH' : ∃ e, OwedStatement.Head i q (surf i q) m e := by
    simp only [OwedStatement.Head,hf,hf',↓reduceIte,FlowHead,hL,hst,hstart] at hH ⊢
    have htw : topWidth q = topWidth s := by simp [topWidth,hL]
    rw [htw]
    cases hH with
    | left _ _ _ h =>
      cases h; rename_i hI hE
      exact ⟨_,.left _ _ _ (.mk _ _ _ _ _ (flowInner_alias_explicit_of_sep hv hname hx' rfl hs hal
        (hnA i s p q hm hstep hO hf hk _ _) hI).choose_spec hE)⟩
    | right _ _ _ h =>
      cases h; rename_i hI hE
      exact ⟨_,.right _ _ _ (.mk _ _ _ _ _ (flowInner_alias_explicit_of_sep hv hname hx' rfl hs hal
        (hnA i s p q hm hstep hO hf hk _ _) hI).choose_spec hE)⟩
  obtain ⟨e,hH'⟩ := hH'
  refine ⟨fin,e ++ e₂,?_,hfin⟩
  rw [hL,tails_congr hEx]
  exact .mk _ _ _ _ _ hH' hT

theorem alias_leaf_of_noAdjacent (h : ExplicitAliasNoAdjacent) : Leaf .here .alias :=
  L4YAML.Tests.Guards.OwedAliasOne.leaf_here_alias_from_explicit
    (alias_flow_explicit_of_noAdjacent h)

#print axioms flow_key_explicit
#print axioms alias_leaf_of_noAdjacent
#print axioms flowInner_alias_explicit_of_sep
end L4YAML.Tests.Guards.OwedAliasExplicit
