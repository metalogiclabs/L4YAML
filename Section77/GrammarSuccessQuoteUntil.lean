import GrammarNativeQuoteSpan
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
namespace L4YAML.Tests.Guards.GrammarSuccessQuoteUntil

lemma quote_structural_no_some {p t : ScannerState} {c : Char}
    (hpk : p.peek?=some c) (hc : QuoteChar c) :
    scanNextToken_dispatchStructural p c ≠ .ok (some t) := by
  have hz : p.peekAt? 0=p.peek? := rfl
  have hmark : atDocumentStart p=false ∧ atDocumentEnd p=false := by
    rcases hc with rfl|rfl <;> simp [atDocumentStart,atDocumentEnd,hz,hpk]
  rcases hc with rfl|rfl <;>
    simp [scanNextToken_dispatchStructural,pure,Except.pure,hmark.1,hmark.2] <;>
    split <;> simp

lemma quote_flow_no_some {p t : ScannerState} {c : Char} (hc : QuoteChar c) :
    scanNextToken_dispatchFlowIndicators p c ≠ .ok (some t) := by
  rcases hc with rfl|rfl <;>
    simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure] <;>
    split <;> simp

lemma quote_block_no_some {p t : ScannerState} {c : Char} (hc : QuoteChar c) :
    scanNextToken_dispatchBlockIndicators p c ≠ .ok (some t) := by
  rcases hc with rfl|rfl <;> simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure]

/-- A successful actual quote step necessarily used the content dispatch,
without assuming any of the earlier scanner guards succeeded independently. -/
theorem successful_quote_dispatch {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c)
    (h : scanNextToken s=.ok (some t)) : scanNextToken_dispatchContent (adOf p) c=.ok t := by
  have hpk := preprocess_peek_eq s p c hp
  cases recipe_of_success h with
  | structural hpre _ hstr =>
    rw [hp] at hpre; cases hpre
    exact (quote_structural_no_some hpk hc hstr).elim
  | flow hpre _ _ _ hfl =>
    rw [hp] at hpre; cases hpre
    exact (quote_flow_no_some hc hfl).elim
  | indicator hpre _ _ _ _ hbl =>
    rw [hp] at hpre; cases hpre
    exact (quote_block_no_some hc hbl).elim
  | content hpre _ _ _ _ _ _ he =>
    rw [hp] at hpre; cases hpre; exact he

/-- Successful native quote dispatch returns the exact grammar endpoint and
real token, regardless of the lexical grammar's context and floor index. -/
theorem dispatch_quote_span {p t : ScannerState} {q r : SurfPos} {c : Char}
    (hc : ScannerSurfCorr p q) (hpk : p.peek?=some c) (hg : QuoteLex c q r)
    (hd : scanNextToken_dispatchContent p c=.ok t) :
    ScannerSurfCorr t r ∧ nativeRole t=.json ∧ LastTokenReal t.tokens := by
  cases hg with
  | double hq =>
    cases hscan : scanDoubleQuoted p with
    | error e => simp [scanNextToken_dispatchContent,bind,Except.bind,hscan] at hd
    | ok u =>
      have hcorr := dq_native_span hc hpk hq hscan
      obtain ⟨v,htok⟩ := L4YAML.Proofs.StreamAccum.scanDoubleQuoted_tokens hscan
      let w := if u.simpleKey.possible then {u with simpleKey := {u.simpleKey with endLine := u.line}} else u
      have he : t=w := by simpa [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,hscan,w] using hd.symm
      subst t
      have hw : w.tokens=u.tokens := by unfold w; split <;> rfl
      refine ⟨?_,?_,?_⟩
      · unfold w; split <;> exact ⟨hcorr.1,hcorr.2,hcorr.3,hcorr.4,hcorr.5,hcorr.6⟩
      · unfold nativeRole; rw [hw,htok,lastRealTokenVal_push (by simp)]; rfl
      · rw [hw,htok]; exact lastTokenReal_push (by simp)
  | single hq hstop =>
    cases hscan : scanSingleQuoted p with
    | error e => simp [scanNextToken_dispatchContent,bind,Except.bind,hscan] at hd
    | ok u =>
      have hcorr := sq_native_span hc hpk hq hstop hscan
      obtain ⟨v,htok⟩ := L4YAML.Proofs.StreamAccum.scanSingleQuoted_tokens hscan
      let w := if u.simpleKey.possible then {u with simpleKey := {u.simpleKey with endLine := u.line}} else u
      have he : t=w := by simpa [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,hscan,w] using hd.symm
      subst t
      have hw : w.tokens=u.tokens := by unfold w; split <;> rfl
      refine ⟨?_,?_,?_⟩
      · unfold w; split <;> exact ⟨hcorr.1,hcorr.2,hcorr.3,hcorr.4,hcorr.5,hcorr.6⟩
      · unfold nativeRole; rw [hw,htok,lastRealTokenVal_push (by simp)]; rfl
      · rw [hw,htok]; exact lastTokenReal_push (by simp)

/-- Both quote forms preserve the actual original document cut on every
successful in-flow step. There is no quote-fold or floor oracle. -/
theorem preserve_flow_quote {i : String} {s p t : ScannerState} {c : Char} {z : SurfPos}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hq : QuoteChar c)
    (src : UntilSourceStep i s p c z) (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t z := by
  have hpk := preprocess_peek_eq s p c hp
  have hqskip := L4YAML.Tests.Guards.GrammarNativeLanding.prep_noncomment_stop hp src.corr (by rcases hq with rfl|rfl <;> decide)
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hn : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have ha := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
    simp [he,hf] at ha
  obtain ⟨hstk,hphase,hrole,_,hlex⟩ := sig_quote src.fragment hn hqskip src.byte hq
  have hrest := src.rest
  rw [←hstk,←hphase,hrole] at hrest
  have hd := successful_quote_dispatch hp hq hs
  rw [adOf_flow_prep path hf hp] at hd
  obtain ⟨hcorr,hout,hreal⟩ := dispatch_quote_span src.corr hpk hlex hd
  have hquestion : ¬ QuestionHead src.landing := by
    intro hq'
    have he := Option.some.inj (src.byte.symm.trans hq'.1)
    rcases hq with rfl|rfl <;> contradiction
  exact preserve_owned_content_until path hf hp src.corr src.role src.phaseSync src.align src.explicitAlign
    (src.real hf) (src.fresh hf) hrest src.delta src.explicitDelta hd hcorr rfl hout hreal (by decide) hquestion hs

lemma quote_shape_all {q r : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char}
    (h : Significant q r a b u v ps rs) (hc : q.chars.head?=some c) (hchar : QuoteChar c) : a=b ∧ ps=rs ∧ v=.json ∧ QuoteLex c q r := by
  cases h with
  | neutral h hn hp hne hout =>
    cases h with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact False.elim (hne rfl)
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ =>
      obtain ⟨d,hd,he⟩ := hout rfl
      have hdc := Option.some.inj (hd.symm.trans hc)
      subst d
      rcases hchar with rfl | rfl <;> simp at he
    | plain h _ _ =>
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf with
      | nonIndicator ch rest col _ hi =>
        simp at hc; subst c
        rcases hchar with rfl|rfl <;> exact False.elim (hi (by decide))
      | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => rcases hchar with rfl|rfl <;> simp at hc
    | quotedSingle h hq _ =>
      have hh : q.chars.head?=some '\'' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
      rw [hh] at hc; cases hc; cases hp; exact ⟨rfl,rfl,rfl,.single h hq⟩
    | quotedDouble h _ =>
      have hh : q.chars.head?=some '"' := by cases h with | mk _ _ _ hl _ _ => cases hl; rfl
      rw [hh] at hc; cases hc; cases hp; exact ⟨rfl,rfl,rfl,.double h⟩
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; rcases hchar with rfl|rfl <;> simp at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; rcases hchar with rfl|rfl <;> simp at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; rcases hchar with rfl|rfl <;> simp at hc
    | dash h | question h _ | colon h _ | gluedColon h | comma h => cases h <;> rcases hchar with rfl|rfl <;> simp at hc
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h <;> rcases hchar with rfl|rfl <;> simp at hc


/-- A block quote's successful transition carries the same source endpoint;
flow ownership is empty on both sides, so no block-line ownership is guessed. -/
theorem preserve_block_quote {i : String} {s p t : ScannerState} {c : Char} {z : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hq : QuoteChar c)
    (src : UntilSourceStep i s p c z) (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t z := by
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hlen : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
  have hstack : s.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen,hz])
  obtain ⟨hstk,hphase,hrole,hlex⟩ := quote_shape_all src.fragment src.byte hq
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
  have hd := successful_quote_dispatch hp hq hs
  have hcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update src.corr
  have hpk : (adOf p).peek?=some c := by rw [adOf_peek]; exact preprocess_peek_eq s p c hp
  obtain ⟨hct,_,_⟩ := dispatch_quote_span hcorr hpk hlex hd
  have hzt : t.flowLevel=0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hd]
    have had : (adOf p).flowLevel=p.flowLevel := by unfold adOf; split <;> rfl
    rw [had]
    rwa [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
  have hsync' := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys (.step path hs)).1
  have hlen' : t.flowStack.toList.reverse.length=t.flowLevel := by simp [hsync'.1]
  have hstack' : t.flowStack.toList.reverse=[] := List.length_eq_zero_iff.mp (by rw [hlen',hzt])
  have hsize := (L4YAML.Tests.Guards.GrammarLiveFlowKey.live_prefix (.step path hs)).explicitSize
  refine ⟨src.finish,.json,src.finalRole,[false],[],[],#[],none,?_,Or.inl hstack',?_,
    L4YAML.Tests.Guards.GrammarNativePhaseStack.Sync.zero hzt,
    L4YAML.Tests.Guards.GrammarOriginAlignment.Aligned.seed hzt,
    L4YAML.Tests.Guards.GrammarExplicitOriginAlignment.ExplicitAligned.seed hsize,?_,?_⟩
  · rw [surf_of_corr (L4YAML.Tests.Guards.RefusalLocal.prefix_input (.step path hs)) hct]
  · rwa [hstack']
  · simp [hstack']
  · simp [ScannerState.inFlow,hzt]

/-- One quote preservation rule covers both block and flow contexts and
selects its exact source fragment before the original document ends. -/
theorem preserve_owned_quote {i : String} {s p t : ScannerState} {c : Char} {z : SurfPos}
    (path : ScanPrefix i s) (ht : OwnedUntil i s z)
    (hbefore : skipSep (surf i s) ≠ skipSep z)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hq : QuoteChar c)
    (hs : scanNextToken s=.ok (some t)) : OwnedUntil i t z := by
  obtain ⟨src⟩ := owned_source_step_before_end path ht hbefore hp (by rcases hq with rfl|rfl <;> decide)
  by_cases hz : s.flowLevel=0
  · exact preserve_block_quote path hz hp hq src hs
  · exact preserve_flow_quote path (by simp [ScannerState.inFlow]; omega) hp hq src hs

#print axioms preserve_owned_quote
#print axioms preserve_block_quote
#print axioms successful_quote_dispatch
#print axioms dispatch_quote_span
#print axioms preserve_flow_quote
end L4YAML.Tests.Guards.GrammarSuccessQuoteUntil
