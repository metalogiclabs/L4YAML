import GrammarSuccessAnchorUntil
import GrammarTapeAlias
import GrammarTapeTag
import GrammarTapeAnchor
import L4YAML.Proofs.Production.NodeProduction
import GrammarSuccessfulRecipe
import GrammarSuccessContentUntil
import GrammarOwnedQuoteUntil
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarNativeQuoteSpan
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarSuccessContentUntil
open L4YAML.Tests.Guards.GrammarOwnedQuoteUntil L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarSourceQuote
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex)
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleTape (Role Can)
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarOwnedColonTape (QuestionHead)
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil
namespace L4YAML.Tests.Guards.GrammarSuccessPropertyUntil

lemma alias_shape_all {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Significant q r a b u v ps rs) (hc : q.chars.head?=some '*') :
    a=b ∧ ps=rs ∧ v=.yaml ∧ SCNsAliasNode q r := by
  cases h with
  | neutral h hn hp hne hout =>
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ =>
      obtain ⟨d,hd,he⟩ := hout rfl
      have hdc := Option.some.inj (hd.symm.trans hc)
      subst d; simp at he
    | plain h _ _ =>
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf with
      | nonIndicator ch rest col _ hi =>
        simp at hc; subst ch; exact False.elim (hi (by decide))
      | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => simp at hc
    | quotedSingle h _ _ | quotedDouble h _ => cases h with | mk _ _ _ hl _ _ => cases hl; simp at hc
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hc
    | alias h _ => cases hp; exact ⟨rfl,rfl,rfl,h⟩
    | dash h | question h _ | colon h _ | gluedColon h | comma h => cases h <;> simp at hc
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> simp at hc

lemma tag_shape_all {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Significant q r a b u v ps rs) (hc : q.chars.head?=some '!') :
    a=b ∧ ps=rs ∧ v=.mid ∧ SCNsTagProperty q r ∧ TagStop r := by
  cases h with
  | neutral h hn hp hne hout =>
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ =>
      obtain ⟨d,hd,he⟩ := hout rfl
      have hdc := Option.some.inj (hd.symm.trans hc)
      subst d; simp at he
    | plain h _ _ =>
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf with
      | nonIndicator ch rest col _ hi =>
        simp at hc; subst ch; exact False.elim (hi (by decide))
      | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => simp at hc
    | quotedSingle h _ _ | quotedDouble h _ => cases h with | mk _ _ _ hl _ _ => cases hl; simp at hc
    | tag h hs => cases hp; exact ⟨rfl,rfl,rfl,h,hs⟩
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hc
    | dash h | question h _ | colon h _ | gluedColon h | comma h => cases h <;> simp at hc
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> simp at hc

lemma native_alias_tokens {s t : ScannerState} (hd : scanNextToken_dispatchContent s '*'=.ok t) :
    ∃ name, t.tokens=s.tokens.push ⟨s.currentPos,.alias name,s.currentPos⟩ := by
  unfold scanNextToken_dispatchContent at hd
  simp only [bind,Except.bind,pure,Except.pure] at hd
  split at hd
  · rename_i h; exact absurd h (by decide)
  · split at hd
    · split at hd
      · simp at hd
      · split at hd
        · simp at hd
        · replace hd := L4YAML.Scanner.aliasArm_scan_ok hd
          exact L4YAML.Proofs.StreamAccum.scanAnchorOrAlias_tokens hd
    · rename_i h; exact absurd rfl h

theorem native_alias_span {p t : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (hpk : p.peek?=some '*') (hg : SCNsAliasNode q r)
    (hd : scanNextToken_dispatchContent p '*'=.ok t) :
    ScannerSurfCorr t r ∧ nativeRole t=.yaml ∧ LastTokenReal t.tokens := by
  obtain ⟨hcorr,_⟩ := L4YAML.Tests.Guards.GrammarTapeAlias.dispatch_alias_receipt hg hc hpk hd
  obtain ⟨name,htok⟩ := native_alias_tokens hd
  refine ⟨hcorr,?_,?_⟩
  · unfold nativeRole; rw [htok,lastRealTokenVal_push (by simp)]; rfl
  · rw [htok]; exact lastTokenReal_push (by simp)

theorem native_tag_span {p t : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (hpk : p.peek?=some '!') (hg : SCNsTagProperty q r) (hm : TagStop r)
    (hd : scanNextToken_dispatchContent p '!'=.ok t) :
    ScannerSurfCorr t r ∧ nativeRole t=.mid ∧ LastTokenReal t.tokens := by
  obtain ⟨hcorr,_⟩ := L4YAML.Tests.Guards.GrammarTapeTag.dispatch_tag_receipt hg hm hc hpk hd
  obtain ⟨handle,suffix,htok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tag_tokens hd
  refine ⟨hcorr,?_,?_⟩
  · unfold nativeRole; rw [htok,lastRealTokenVal_push (by simp)]; rfl
  · rw [htok]; exact lastTokenReal_push (by simp)

theorem preserve_owned_alias {i : String} {s p t : ScannerState} {z : SurfPos}
    (path : ScanPrefix i s) (ht : OwnedUntil i s z) (hbefore : skipSep (surf i s) ≠ skipSep z)
    (hp : scanNextToken_preprocess s=.ok (some (p,'*'))) (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t z := by
  obtain ⟨src⟩ := owned_source_step_before_end path ht hbefore hp (by decide)
  obtain ⟨hstk,hphase,hrole,hlex⟩ := alias_shape_all src.fragment src.byte
  have hd := L4YAML.Tests.Guards.GrammarTapeAlias.native_alias_dispatch hp hs
  have hpk := preprocess_peek_eq s p '*' hp
  by_cases hz : s.flowLevel=0
  · have hcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update src.corr
    have ha : (adOf p).peek?=some '*' := by rw [adOf_peek]; exact hpk
    obtain ⟨hct,_,_⟩ := native_alias_span hcorr ha hlex hd
    exact preserve_block_content path hz hp src hs hstk hphase hrole hd hct
  · have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    have hrest := src.rest
    rw [←hstk,←hphase,hrole] at hrest
    rw [adOf_flow_prep path hf hp] at hd
    obtain ⟨hct,hout,hreal⟩ := native_alias_span src.corr hpk hlex hd
    have hquestion : ¬ QuestionHead src.landing := by intro h; have he := Option.some.inj (src.byte.symm.trans h.1); contradiction
    exact preserve_owned_content_until path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
      (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hct rfl hout hreal (by decide) hquestion hs

theorem preserve_owned_tag {i : String} {s p t : ScannerState} {z : SurfPos}
    (path : ScanPrefix i s) (ht : OwnedUntil i s z) (hbefore : skipSep (surf i s) ≠ skipSep z)
    (hp : scanNextToken_preprocess s=.ok (some (p,'!'))) (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t z := by
  obtain ⟨src⟩ := owned_source_step_before_end path ht hbefore hp (by decide)
  obtain ⟨hstk,hphase,hrole,hlex,hstop⟩ := tag_shape_all src.fragment src.byte
  have hd := L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hs
  have hpk := preprocess_peek_eq s p '!' hp
  by_cases hz : s.flowLevel=0
  · have hcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update src.corr
    have ha : (adOf p).peek?=some '!' := by rw [adOf_peek]; exact hpk
    obtain ⟨hct,_,_⟩ := native_tag_span hcorr ha hlex hstop hd
    exact preserve_block_content path hz hp src hs hstk hphase hrole hd hct
  · have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    have hrest := src.rest
    rw [←hstk,←hphase,hrole] at hrest
    rw [adOf_flow_prep path hf hp] at hd
    obtain ⟨hct,hout,hreal⟩ := native_tag_span src.corr hpk hlex hstop hd
    have hquestion : ¬ QuestionHead src.landing := by intro h; have he := Option.some.inj (src.byte.symm.trans h.1); contradiction
    exact preserve_owned_content_until path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
      (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hct rfl hout hreal (by decide) hquestion hs

#print axioms preserve_owned_tag
#print axioms preserve_owned_alias
end L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
