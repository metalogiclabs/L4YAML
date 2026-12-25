import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.PreprocessIndentStable
namespace L4YAML.Tests.Guards.AliasTransportStandalone

/-- Last block property has an actual successful property step as producer. -/
lemma property_step_of_prefix {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hdp : sc.directivesPresent = false) (hpl : PropLast sc) :
    ∃ prev p c, ScanPrefix input prev ∧ prev.flowLevel = 0 ∧
      scanNextToken_preprocess prev = .ok (some (p,c)) ∧
      scanNextToken prev = .ok (some sc) ∧ ContentStep p sc c ∧ (c = '&' ∨ c = '!') := by
  cases path with
  | seed =>
    obtain ⟨tok, ht, hv⟩ := hpl
    have htok : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
      unfold scanSeed
      split
      · exact consumeBOM_preserves_tokens _
      · rfl
    rw [htok] at ht
    simp only [ScannerState.emit,Array.back?_push,Option.some.injEq] at ht
    subst ht
    cases hv
  | @step prev sc path hok =>
    obtain ⟨q,c,hq,hk⟩ := step_kind hok
    have hfl := preprocess_preserves_flowLevel _ _ _ hq
    rcases hk with ⟨_,_,_,hd⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp
      cases hdp
    · exfalso
      rcases hm with ⟨_,rfl⟩ | ⟨_,hd⟩
      · exact not_propLast_docStart q hpl
      · obtain ⟨ends,de,htk,_,hde⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q sc hd
        obtain ⟨t,ht,hv⟩ := hpl
        have htoks : sc.tokens = (q.tokens.toList ++ ends).toArray.push de := by
          apply Array.ext'
          simpa using htk
        rw [htoks,Array.back?_push] at ht
        obtain rfl := Option.some.inj ht
        rw [hde] at hv
        cases hv
    · exfalso
      rcases Nat.eq_zero_or_pos prev.flowLevel with hz | hz
      · have := flow_dispatch_open hf (by rw [adOf_flowLevel,hfl]; exact hz)
        omega
      · exact (nodeLast_of_flowClose hf (by rw [adOf_flowLevel,hfl]; exact hz) h0).not_propLast hpl
    · exact (TPendingNode.not_propLast_dispatchBlock hi.2 hpl).elim
    · by_cases hpr : c = '&' ∨ c = '!'
      · have hfc := dispatchContent_preserves_flowLevel _ _ _ hc.2.2
        have hprev : prev.flowLevel = 0 := by rw [← hfl,← adOf_flowLevel q]; exact hfc.symm.trans h0
        exact ⟨prev,q,c,path,hprev,hq,hok,hc,hpr⟩
      · exact ((nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h))).not_propLast hpl).elim

/-- Preserve the last real property across zero or two reserved placeholders. -/
lemma propLast_right_bounded {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hr : p.currentIndent < (p.col : Int))
    (hpl : PropLast s) :
    s.allowDirectives = false ∧
      ∃ a, lastRealTokenBefore? p.tokens p.tokens.size = some a ∧ a.val.isNodeProperty = true := by
  have hdp : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hc.1
  obtain ⟨prev,q,c,path,h0,hq,_,hcs,hc'⟩ :=
    property_step_of_prefix B.2.2.1 B.2.1 hdp hpl
  have hdir : s.allowDirectives = false :=
    (L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ hcs.2.2).trans
      (allowDirectives_update_false q)
  have hkeep := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 hc.not_boundary) hp).resolve_right (by omega)
  have hreal := lastReal_of_prefix B.2.2.1 hdp
  obtain ⟨u,hu,hup⟩ := hpl
  have hrreal : lastRealToken? s.tokens = some u := by
    obtain ⟨ts,a,hts⟩ := Array.eq_push_of_size_ne_zero (xs := s.tokens) (by
      intro h; rw [Array.eq_empty_of_size_eq_zero h] at hu; cases hu)
    rw [hts,Array.back?_push] at hu
    obtain rfl := Option.some.inj hu
    rw [hts]
    exact lastRealToken_push (by intro h; rw [h] at hup; cases hup)
  refine ⟨hdir,u,?_,hup⟩
  change lastRealToken? p.tokens = some u
  rcases preprocess_tokens_of_indents_eq hp hkeep with he | ⟨a,ha,he⟩
  · rw [he]; exact hrreal
  · rw [he,lastRealToken_push_two_ph_of_real ha ha hreal]
    exact hrreal


/-- The missing exact bounded transport of item 931, without any of the
experimental colon, indicator, content or common-key proof modules. -/
lemma alias_on_prop_transport_actual {input : String} {s p t : ScannerState}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,'*')))
    (hc : ContentStep p t '*') (hr : p.currentIndent < (p.col : Int))
    (hpl : PropLast s) : AliasOnProp s p '*' := by
  obtain ⟨hd,h⟩ := propLast_right_bounded B hp hc hr hpl
  exact ⟨hd,rfl,h⟩

#print axioms alias_on_prop_transport_actual
end L4YAML.Tests.Guards.AliasTransportStandalone
