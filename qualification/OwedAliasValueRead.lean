import OwedAliasThree
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedAliasRest
namespace L4YAML.Tests.Guards.OwedAliasValueRead

lemma flowTail_not_star {n : Nat} {c : YamlContext} {top : Bool} {a b : SurfPos}
    {e : List Event} (hs : (skipSep a).chars.head? = some '*')
    (h : FlowTail n c top a b e) : False := by
  cases h; rename_i hsep hrest
  cases hrest with
  | left _ _ _ hcl =>
    obtain ⟨he,_⟩ := close_start hcl
    have hq := gopt_sep_det hsep.1 (estop_sepStop he)
    rw [←hq] at hs
    cases top <;> cases hcl.1 <;> simp at hs
  | right _ _ _ h =>
    cases h; rename_i hcomma _
    have hq := gopt_sep_det hsep.1 (lit_sepStop hcomma.1 (by decide) (by decide) (by decide))
    rw [←hq] at hs
    cases hcomma.1
    simp at hs

/-- At a flow value, an actual alias consumes the complete value.
The post-entry relation may therefore take the empty finished-node arm. -/
lemma flowInner_alias_value {n : Nat} {c : YamlContext} {i : String} {s q : ScannerState}
    {st : List Bool} {a b a' : SurfPos} {e : List Event}
    (hv : (realToks s).head?.map (·.val) = some .value)
    (hq : ∃ name, (realToks q).head?.map (·.val) = some (.alias name))
    (hs : (skipSep a).chars.head? = some '*')
    (hal : SCNsAliasNode (skipSep a) a')
    (h : FlowInner n c i s st a b e) :
    ∃ e', FlowInner n c i q st a' b e' := by
  cases st with
  | nil => exact h.elim
  | cons top rest =>
    obtain ⟨name,hname⟩ := hq
    cases h; rename_i m e₁ e₂ hh ho
    suffices H : ∃ e', TAlt (TSeq (FlowEntry n c i q top).1 (FlowTail n c top))
        (FlowEntry n c i q top).2 a' m e' from ⟨_,.mk _ m _ _ _ H.choose_spec ho⟩
    have hnone : (FlowEntry n c i s top).2 = Nope := by simp [FlowEntry,hv]
    cases hh with
    | right _ _ _ h =>
      rw [hnone] at h; exact h.elim
    | left _ _ _ h =>
      cases h; rename_i hval htail
      simp only [FlowEntry,hv] at hval
      cases hval with
      | left _ _ _ h => obtain ⟨rfl,rfl⟩ := h; exact (flowTail_not_star hs htail).elim
      | right _ _ _ h =>
        cases h; rename_i sep hnode
        have hstart := gopt_sep_det sep.1 (node_sepStop hnode)
        have ha := alias_of_node hnode (hstart ▸ hs)
        have hend := alias_det (hstart ▸ hal) ha
        subst hend
        refine ⟨_,.left _ _ _ (.mk _ _ _ [] _ ?_ htail)⟩
        simp only [FlowEntry,hname,finished,↓reduceIte]
        exact .left _ _ _ ⟨rfl,rfl⟩

theorem alias_flow_value_read {i : String} {s q : ScannerState}
    (hf : s.flowLevel ≠ 0) (hC : Cursor i s)
    (hs : (skipSep (surf i s)).chars.head? = some '*')
    (hF : FlowFacts i s q)
    (hv : (realToks s).head?.map (·.val) = some .value) : Cursor i q := by
  obtain ⟨_,hf',hst,hL,hstart,hAlias,hE,hEx,hal,_⟩ := hF
  have hq : ∃ name, (realToks q).head?.map (·.val) = some (.alias name) := by
    unfold lastIs at hAlias
    cases h : (realToks q).head? with
    | none => simp [h] at hAlias
    | some a =>
      cases ht : a.val <;> simp_all [isAlias]
  obtain ⟨fin,ev,hC,hfin⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hT
  have hH' : ∃ e, OwedStatement.Head i q (surf i q) m e := by
    simp only [OwedStatement.Head,hf,hf',↓reduceIte,FlowHead,hL,hst,hstart] at hH ⊢
    have htw : topWidth q = topWidth s := by simp [topWidth,hL]
    rw [htw]
    cases hH with
    | left _ _ _ h =>
      cases h; rename_i hI hE
      exact ⟨_,.left _ _ _ (.mk _ _ _ _ _ (flowInner_alias_value hv hq hs hal hI).choose_spec hE)⟩
    | right _ _ _ h =>
      cases h; rename_i hI hE
      exact ⟨_,.right _ _ _ (.mk _ _ _ _ _ (flowInner_alias_value hv hq hs hal hI).choose_spec hE)⟩
  obtain ⟨e,hH'⟩ := hH'
  refine ⟨fin,e ++ e₂,?_,hfin⟩
  rw [hL,tails_congr hEx]
  exact .mk _ _ _ _ _ hH' hT

#print axioms flowInner_alias_value
#print axioms alias_flow_value_read
end L4YAML.Tests.Guards.OwedAliasValueRead
