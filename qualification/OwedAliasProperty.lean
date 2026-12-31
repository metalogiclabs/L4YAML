import PropertyParkRefutation
import RootAliasPredecessor
import Tests.Guards.Proofs.OwedAliasRest
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.PropertyParkRefutation
open L4YAML.Tests.Guards.RootAliasPredecessor
namespace L4YAML.Tests.Guards.OwedAliasProperty

lemma props_nonempty_last {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (hd : s.directivesPresent = false)
    (hp : (propsOf s).isEmpty = false) : PropLast s := by
  have hr := lastReal_of_prefix path hd
  obtain ⟨L,t,ht⟩ := Array.eq_push_of_size_ne_zero (xs := s.tokens) (by have := hr.1; omega)
  have hn : t.val ≠ .placeholder := by
    have he := hr.2
    rw [ht,Array.size_push] at he
    simpa [push_getElem!_top] using he
  by_cases hprop : t.val.isNodeProperty = true
  · exact ⟨t,by rw [ht,Array.back?_push],hprop⟩
  · simp [propsOf,ht,show t.val.isNodeProperty = false by simpa using hprop,hn] at hp

lemma property_origin_of_prefix {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (h_dp : sc.directivesPresent = false) (hpl : PropLast sc) :
    ∃ s p c, ScanPrefix input s ∧ scanNextToken s = .ok (some sc) ∧
      scanNextToken_preprocess s = .ok (some (p,c)) ∧ p.inFlow = false ∧
      (c = '&' ∨ c = '!') ∧ scanNextToken_dispatchContent (adOf p) c = .ok sc := by
  cases path with
  | seed =>
    obtain ⟨t,ht,hv,_⟩ := L4YAML.Tests.Guards.PositionalStepProofs.seed_tokens input
    obtain ⟨u,hu,hprop⟩ := hpl
    have hback : (scanSeed input).tokens.back? = some t := by
      simp [Array.back?,ht]
    rw [hback] at hu
    obtain rfl := Option.some.inj hu
    rw [hv] at hprop; cases hprop
  | @step p sc hp h_ok =>
    obtain ⟨q, c, hq, hk⟩ := step_kind h_ok
    have hfl : q.flowLevel = p.flowLevel :=
      L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hq
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨hG, hb, hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at h_dp; cases h_dp
    · exfalso
      rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
      · exact not_propLast_docStart q hpl
      · obtain ⟨ends, de, htk, -, hde⟩ :=
          L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q sc hd
        obtain ⟨t, ht, hv⟩ := hpl
        have he : sc.tokens = (q.tokens.toList ++ ends).toArray.push de := by
          apply Array.ext'
          simpa using htk
        rw [he, Array.back?_push] at ht
        obtain rfl := Option.some.inj ht
        rw [hde] at hv; cases hv
    · exfalso
      rcases Nat.eq_zero_or_pos p.flowLevel with hz | hz
      · have := flow_dispatch_open hf (by rw [adOf_flowLevel, hfl]; exact hz)
        omega
      · exact (nodeLast_of_flowClose hf (by rw [adOf_flowLevel, hfl]; exact hz) h0).not_propLast hpl
    · exact absurd hpl (TPendingNode.not_propLast_dispatchBlock hi.2)
    · by_cases hpr : c = '&' ∨ c = '!'
      · have hfc := dispatchContent_preserves_flowLevel _ _ _ hc.2.2
        have hqf : q.inFlow = false := by unfold ScannerState.inFlow; rw [← adOf_flowLevel q,← hfc,h0]; rfl
        exact ⟨p,q,c,hp,h_ok,hq,hqf,hpr,hc.2.2⟩
      · exact absurd hpl (nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h))).not_propLast

lemma property_park_of_prefix {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hd : sc.directivesPresent = false) (hpl : PropLast sc) : PropertyPark sc := by
  obtain ⟨s,p,c,hs,hstep,hpre,hf,hpr,hc⟩ := property_origin_of_prefix path h0 hd hpl
  exact property_park_actual hs hstep hpre hf hpr hc

lemma property_park_strict_floor {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hd : sc.directivesPresent = false) (hpl : PropLast sc) : topWidth sc < sc.col := by
  obtain ⟨s,p,c,hs,hstep,hpre,hf,hpr,hc⟩ := property_origin_of_prefix path h0 hd hpl
  obtain ⟨_,_,_,_,hcol⟩ := L4YAML.Tests.Guards.DanglingContentRelay.property_park_flags hs hstep hpre hf hpr hc
  have hflow := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hpre
  have hsf : s.inFlow = false := by unfold ScannerState.inFlow at hf ⊢; rwa [hflow] at hf
  have hn := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false hsf hpre
  have b := bundle_of_prefix hs
  have hfloor := (L4YAML.Proofs.ColFloor.preprocess_colfloor hpre b.cf b.base).floor hn
  have hinds : sc.indents = p.indents := by
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hc]
    unfold adOf; split <;> rfl
  rw [L4YAML.Tests.Guards.OwedStepFacts.topWidth_eq path,
    L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq hinds]
  omega

theorem alias_prop_allowed : AliasPropAllowed := by
  intro i s p q ⟨path,hstep,hpre,hc⟩ hf hp
  have hd := star_step_directives_false hpre hstep
  have hds : s.directivesPresent = false := by
    rwa [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent s p '*' hpre]
  obtain ⟨_,hcol,hnic,hska,hr,_,⟨t,ht,htp,htl⟩⟩ :=
    property_park_of_prefix path hf hds (props_nonempty_last path hds hp)
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  have hsp : sp.col ≠ 0 := by rw [hcorr.col_eq]; omega
  have hnf : p.inFlow = false := by
    simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre,hf]
  obtain ⟨sp_mid,sp_ws,sp_prep,hd,hw,hm,hcp,he,hlt⟩ :=
    preprocess_some_ssl_comments_anyCol s sp p '*' hcorr hpre
  rcases hd with ⟨_,_,_,hre⟩ | ⟨_,hst,_,htok,_⟩
  · exact (hre hsp hnf).2.2.1
  · obtain ⟨hline,_,hreal,_⟩ := hst hnic hr
    have hprop : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line = true := by
      have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
      have hadl : (adOf p).line = p.line := by unfold adOf; split <;> rfl
      rw [hadt,hadl,hline]
      exact L4YAML.Proofs.PropsRunLineCoupling.lastTokenIsNodePropertyOnLine_of_last (hreal.trans ht) htp htl
    have hbad := lastTokenIsNodeProperty_false_of_dispatch hc
    simp [lastTokenIsNodeProperty,hprop] at hbad

#print axioms alias_prop_allowed
#print axioms property_park_strict_floor
end L4YAML.Tests.Guards.OwedAliasProperty
