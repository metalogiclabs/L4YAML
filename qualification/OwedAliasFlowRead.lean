import OwedAliasSeqRead
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.OwedAliasValueRead
open L4YAML.Tests.Guards.OwedAliasMapRead
open L4YAML.Tests.Guards.OwedAliasSeqRead
open L4YAML.Tests.Guards.OwedAliasFlowFacts
open L4YAML.Tests.Guards.FlowAlphabet
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.FlowReplay
namespace L4YAML.Tests.Guards.OwedAliasFlowRead

lemma flowInner_alias_entry {n : Nat} {c : YamlContext} {i : String} {s q : ScannerState}
    {st : List Bool} {a b a' : SurfPos} {e : List Event} {name : String}
    (hv : lastIs s entryOpen = true)
    (hn : (realToks q).head?.map (·.val) = some (.alias name))
    (hk : keyOk q = true)
    (hs : (skipSep a).chars.head? = some '*') (hal : SCNsAliasNode (skipSep a) a')
    (h : FlowInner n c i s st a b e) : ∃ e', FlowInner n c i q st a' b e' := by
  cases st with
  | nil => exact h.elim
  | cons top rest =>
    have hentry : FlowEntry n c i s top =
        (TSeq (OSep n c) (if top then TFlowSeqEntry n c else TFlowMapEntry n c), TSeq (OSep n c) (Close top)) := by
      unfold lastIs at hv
      cases hh : (realToks s).head? with
      | none => simp [hh] at hv
      | some t => cases ht : t.val <;> simp_all [entryOpen,FlowEntry]
    cases h; rename_i m e₁ e₂ hh ho
    suffices H : ∃ e', TAlt (TSeq (FlowEntry n c i q top).1 (FlowTail n c top))
        (FlowEntry n c i q top).2 a' m e' from ⟨_,.mk _ m _ _ _ H.choose_spec ho⟩
    rw [hentry] at hh
    cases hh with
    | right _ _ _ h =>
      cases h; rename_i hsep hcl
      obtain ⟨hclose,_⟩ := close_start hcl
      have hq := gopt_sep_det hsep.1 (estop_sepStop hclose)
      rw [←hq] at hs
      cases top <;> cases hcl.1 <;> simp at hs
    | left _ _ _ h =>
      cases h; rename_i hent htail
      cases hent; rename_i hsep he
      cases top
      · have hmap : TFlowMapEntry n c _ _ _ := he
        have he := gopt_sep_det hsep.1 (eshape_sepStop (mapEntry_shape hmap))
        obtain ⟨e',hmap'⟩ := map_alias_entry hn (he ▸ hs) (he ▸ hal) hmap
        exact ⟨_,.left _ _ _ (.mk _ _ _ _ _ hmap' htail)⟩
      · have hseq : TFlowSeqEntry n c _ _ _ := he
        have he := gopt_sep_det hsep.1 (eshape_sepStop (seqEntry_shape hseq))
        obtain ⟨e',hseq'⟩ := seq_alias_entry hn hk (he ▸ hs) (he ▸ hal) hseq
        exact ⟨_,.left _ _ _ (.mk _ _ _ _ _ hseq' htail)⟩

theorem alias_flow_entry_read {i : String} {s q : ScannerState}
    (hf : s.flowLevel ≠ 0) (hC : Cursor i s)
    (hs : (skipSep (surf i s)).chars.head? = some '*')
    (hF : FlowFacts i s q) (hv : lastIs s entryOpen = true) : Cursor i q := by
  obtain ⟨_,hf',hst,hL,hstart,hAlias,hE,hEx,hal,hk⟩ := hF
  have hq : ∃ name, (realToks q).head?.map (·.val) = some (.alias name) := by
    unfold lastIs at hAlias
    cases h : (realToks q).head? with
    | none => simp [h] at hAlias
    | some a => cases ht : a.val <;> simp_all [isAlias]
  obtain ⟨name,hname⟩ := hq
  obtain ⟨fin,ev,hC,hfin⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hT
  have hH' : ∃ e, OwedStatement.Head i q (surf i q) m e := by
    simp only [OwedStatement.Head,hf,hf',↓reduceIte,FlowHead,hL,hst,hstart] at hH ⊢
    have htw : topWidth q = topWidth s := by simp [topWidth,hL]
    rw [htw]
    cases hH with
    | left _ _ _ h =>
      cases h; rename_i hI hE
      exact ⟨_,.left _ _ _ (.mk _ _ _ _ _ (flowInner_alias_entry hv hname (hk hv) hs hal hI).choose_spec hE)⟩
    | right _ _ _ h =>
      cases h; rename_i hI hE
      exact ⟨_,.right _ _ _ (.mk _ _ _ _ _ (flowInner_alias_entry hv hname (hk hv) hs hal hI).choose_spec hE)⟩
  obtain ⟨e,hH'⟩ := hH'
  refine ⟨fin,e ++ e₂,?_,hfin⟩
  rw [hL,tails_congr hEx]
  exact .mk _ _ _ _ _ hH' hT

lemma simple_colon_not_star {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event}
    (hs : (skipSep a).chars.head? = some '*')
    {R : TRel} (h : TSeq (Lift (RSeq (GOpt SSeparateInLine) (GLit ':'))) R a b e) : False := by
  cases h; rename_i hsep hrest
  obtain ⟨u,hopt,hcolon⟩ := hsep.1
  have hstop := lit_sepStop hcolon (by decide) (by decide) (by decide)
  have heq : skipSep a = u := by
    cases hopt with
    | none => exact skipSep_stop hstop
    | some _ h => rw [sepInLine_skip h,skipSep_stop hstop]
  rw [heq] at hs
  cases hcolon; simp at hs

lemma full_colon_not_star {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event}
    (hs : (skipSep a).chars.head? = some '*')
    {R : TRel} (h : TSeq (OSep n c) (TSeq (Lift (GLit ':')) R) a b e) : False := by
  cases h; rename_i hsep hrest
  cases hrest; rename_i hcolon _
  have heq := gopt_sep_det hsep.1 (lit_sepStop hcolon.1 (by decide) (by decide) (by decide))
  rw [←heq] at hs
  cases hcolon.1; simp at hs

lemma flowInner_finished_not_star {n : Nat} {c : YamlContext} {i : String}
    {s : ScannerState} {st : List Bool} {a b : SurfPos} {e : List Event}
    (hf : lastIs s finished = true) (hs : (skipSep a).chars.head? = some '*')
    (h : FlowInner n c i s st a b e) : False := by
  cases st with
  | nil => exact h.elim
  | cons top rest =>
    have hent : FlowEntry n c i s top =
        (OptT (if top && !flowExplicitOpen i s then
            Guard (keyOk s = true) (TSeq (Lift (RSeq (GOpt SSeparateInLine) (GLit ':')))
              (OptT (TSeq (if jsonLast i s then OSep n c else Lift (SSeparate n c)) (TFlowNode n c))))
          else TSeq (OSep n c) (TSeq (Lift (GLit ':'))
              (OptT (TSeq (if jsonLast i s then OSep n c else Lift (SSeparate n c)) (TFlowNode n c))))),Nope) := by
      unfold lastIs at hf
      cases hh : (realToks s).head? with
      | none => simp [hh] at hf
      | some t => cases ht : t.val <;> simp_all [finished,FlowEntry]
    cases h; rename_i hh _
    rw [hent] at hh
    cases hh with
    | right _ _ _ h => exact h.elim
    | left _ _ _ h =>
      cases h; rename_i hnode htail
      cases hnode with
      | left _ _ _ h => obtain ⟨rfl,rfl⟩ := h; exact flowTail_not_star hs htail
      | right _ _ _ h =>
        split at h
        · exact simple_colon_not_star (n:=n) (c:=c) hs h.2
        · exact full_colon_not_star hs h

lemma flow_tail_cases {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (hf : s.flowLevel ≠ 0) :
    lastIs s entryOpen = true ∨ (realToks s).head?.map (·.val) = some .value ∨
      lastIs s finished = true ∨ lastIs s (·.isNodeProperty) = true ∨ lastIs s (· == .key) = true := by
  have hdp : s.directivesPresent = false := by
    by_cases h : s.directivesPresent = true
    · exact (hf (L4YAML.Tests.Guards.OwedDirectiveShape.quiet_flow_zero path
        ((dirInv_of_prefix path).2.dpAD h))).elim
    · simpa using h
  obtain ⟨L,t,hL,hr,_⟩ := tail_of_prefix path hdp
  have hlast : (realToks s).head? = some t := by simp [realToks,hL,hr]
  have harr : s.tokens = L.toArray.push t := by apply Array.toList_inj.mp; simpa using hL
  let j := L.length
  have hj : j < s.tokens.size := by simp [j,harr]
  have hsz : j+1 = s.tokens.size := by simp [j,harr]
  have helem : s.tokens[j].val = t.val := by simp [harr,j]
  have ha : Allowed t.val := by
    by_cases hb : isBracket t.val = true
    · exact .inr (.inl hb)
    have hnext := flowNesting_non_flow_step s.tokens j hj
      (by rw [helem]; intro h; simp [h,isBracket] at hb)
      (by rw [helem]; intro h; simp [h,isBracket] at hb)
      (by rw [helem]; intro h; simp [h,isBracket] at hb)
      (by rw [helem]; intro h; simp [h,isBracket] at hb)
    rw [hsz,(fn_inv_of_prefix path).2.1] at hnext
    have h := alphabet_of_prefix path j hj (by omega)
    rwa [helem] at h
  cases ht : t.val <;> simp_all [lastIs,entryOpen,finished,Allowed,L4YAML.Proofs.FlowReplay.plainTok,isBracket,isReal,YamlToken.isNodeProperty]

theorem alias_flow_read : AliasFlowRead := by
  intro i s q path hstep hf hC hs hF hnkey
  rcases flow_tail_cases path hf with he | hv | hfin | hprop | hkey
  · exact alias_flow_entry_read hf hC hs hF he
  · exact alias_flow_value_read hf hC hs hF hv
  · obtain ⟨fin,ev,hC,hfin'⟩ := hC
    cases hC; rename_i hH hT
    simp only [OwedStatement.Head,hf,↓reduceIte,FlowHead] at hH
    cases hH with
    | left _ _ _ h =>
      cases h; rename_i hI _
      exact (flowInner_finished_not_star hfin hs hI).elim
    | right _ _ _ h =>
      cases h; rename_i hI _
      exact (flowInner_finished_not_star hfin hs hI).elim
  · rw [hF.1] at hprop; cases hprop
  · rw [hnkey] at hkey; cases hkey

#print axioms flowInner_alias_entry
#print axioms alias_flow_read
#print axioms flowInner_finished_not_star
#print axioms alias_flow_entry_read
end L4YAML.Tests.Guards.OwedAliasFlowRead
