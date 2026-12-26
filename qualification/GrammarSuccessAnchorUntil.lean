import GrammarSuccessQuoteUntil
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
namespace L4YAML.Tests.Guards.GrammarSuccessAnchorUntil

theorem preserve_block_content {i : String} {s p t : ScannerState} {c : Char} {z : SurfPos} {y : Role}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (src : UntilSourceStep i s p c z) (hs : scanNextToken s=.ok (some t))
    (hstk : s.flowStack.toList.reverse=src.nextStack) (hphase : src.phase=src.nextPhase) (hrole : src.after=y)
    (hd : scanNextToken_dispatchContent (adOf p) c=.ok t) (hct : ScannerSurfCorr t src.finish) : OwnedUntil i t z := by
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hlen : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
  have hstack : s.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen,hz])
  have hnext : src.nextStack=[] := hstk.symm.trans hstack
  have hps : src.phase=[false] := L4YAML.Tests.Guards.GrammarNativePhaseStack.Sync.zero_list src.phaseSync hz
  have hrest := src.rest
  rw [hnext,←hphase,hps,hrole] at hrest
  have hls : src.nextLive=[] := by
    cases he : src.nextLive with
    | nil => rfl
    | cons n ns =>
      have hb := hrest.erase.erase.live_bounds n (by simp [he])
      simp at hb; omega
  have hex : src.nextExplicit=[] := by
    cases he : src.nextExplicit with
    | nil => rfl
    | cons n ns =>
      have hb := hrest.erase.explicit_bounds n (by simp [he])
      simp at hb; omega
  rw [hls,hex] at hrest
  have hzt : t.flowLevel=0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hd]
    have had : (adOf p).flowLevel=p.flowLevel := by unfold adOf; split <;> rfl
    rw [had]
    rwa [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
  have hsync' := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys (.step path hs)).1
  have hlen' : t.flowStack.toList.reverse.length=t.flowLevel := by simp [hsync'.1]
  have hstack' : t.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen',hzt])
  have hsize := (L4YAML.Tests.Guards.GrammarLiveFlowKey.live_prefix (.step path hs)).explicitSize
  refine ⟨src.finish,y,src.finalRole,[false],[],[],#[],none,?_,Or.inl hstack',?_,
    L4YAML.Tests.Guards.GrammarNativePhaseStack.Sync.zero hzt,
    L4YAML.Tests.Guards.GrammarOriginAlignment.Aligned.seed hzt,
    L4YAML.Tests.Guards.GrammarExplicitOriginAlignment.ExplicitAligned.seed hsize,?_,?_⟩
  · rw [surf_of_corr (L4YAML.Tests.Guards.RefusalLocal.prefix_input (.step path hs)) hct]
  · rwa [hstack']
  · simp [hstack']
  · simp [ScannerState.inFlow,hzt]

lemma anchor_shape_all {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Significant q r a b u v ps rs) (hc : q.chars.head?=some '&') :
    a=b ∧ ps=rs ∧ v=.mid ∧ SCNsAnchorProperty q r := by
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
    | anchor h => cases hp; exact ⟨rfl,rfl,rfl,h⟩
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hc
    | dash h | question h _ | colon h _ | gluedColon h | comma h => cases h <;> simp at hc
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> simp at hc

/-- Successful native anchor consumes the original grammar span and yields
the correct property role. The anchor name set update cannot move the cursor. -/
theorem native_anchor_span {p t : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (hpk : p.peek?=some '&') (hg : SCNsAnchorProperty q r)
    (hd : scanNextToken_dispatchContent p '&'=.ok t) :
    ScannerSurfCorr t r ∧ nativeRole t=.mid ∧ LastTokenReal t.tokens := by
  obtain ⟨z,hz,_,hcorr⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchorProp_prod p q hc hpk hd
  cases anchor_det hg hz
  obtain ⟨name,htok⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchor_tokens hd
  refine ⟨hcorr,?_,?_⟩
  · unfold nativeRole; rw [htok,lastRealTokenVal_push (by simp)]; rfl
  · rw [htok]; exact lastTokenReal_push (by simp)

theorem preserve_owned_anchor {i : String} {s p t : ScannerState} {z : SurfPos}
    (path : ScanPrefix i s) (ht : OwnedUntil i s z) (hbefore : skipSep (surf i s) ≠ skipSep z)
    (hp : scanNextToken_preprocess s=.ok (some (p,'&'))) (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t z := by
  obtain ⟨src⟩ := owned_source_step_before_end path ht hbefore hp (by decide)
  obtain ⟨hstk,hphase,hrole,hlex⟩ := anchor_shape_all src.fragment src.byte
  have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs
  have hpk := preprocess_peek_eq s p '&' hp
  by_cases hz : s.flowLevel=0
  · have hcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update src.corr
    have ha : (adOf p).peek?=some '&' := by rw [adOf_peek]; exact hpk
    obtain ⟨hct,_,_⟩ := native_anchor_span hcorr ha hlex hd
    exact preserve_block_content path hz hp src hs hstk hphase hrole hd hct
  · have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    have hrest := src.rest
    rw [←hstk,←hphase,hrole] at hrest
    rw [adOf_flow_prep path hf hp] at hd
    obtain ⟨hct,hout,hreal⟩ := native_anchor_span src.corr hpk hlex hd
    have hquestion : ¬ QuestionHead src.landing := by intro h; have he := Option.some.inj (src.byte.symm.trans h.1); contradiction
    exact preserve_owned_content_until path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
      (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hct rfl hout hreal (by decide) hquestion hs

#print axioms preserve_block_content
#print axioms native_anchor_span
#print axioms preserve_owned_anchor
end L4YAML.Tests.Guards.GrammarSuccessAnchorUntil
