import ReturnBlock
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
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarRoleTape (Action Need Read)
open L4YAML.Tests.Guards.GrammarReceiptTape (Neutral)
open L4YAML.Tests.Guards.GrammarTapeMarker
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarNativePhaseStack
open L4YAML.Tests.Guards.GrammarOriginAlignment L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.CharPredicates
open L4YAML.Tests.Guards.ReturnBlock
open L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil
open L4YAML.Tests.Guards.ReturnInduction
open L4YAML.Tests.Guards.GrammarOwnedDispatch (Indicator)
open L4YAML.Tests.Guards.GrammarOwnedContentUntil
namespace L4YAML.Tests.Guards.ReturnScalar

lemma before_end {i : String} {s t : ScannerState} {k : Nat}
    (path : ScanPrefix i s) (hn : scanNextToken s=.ok (some t)) :
    skipSep (surf i s) ≠ skipSep ⟨[],k⟩ := by
  intro he
  apply exhausted_no_success path _ hn
  rw [he]; simp [skipSep,skip]

lemma indicators {i : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) (ht : OwnedCut i s)
    (hd : IndicatorStep p t c) : OwnedCut i t := by
  have hb : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok (some t) := hd.2
  have hc := IndicatorStep.char hd
  apply at_zero path hz hp hn ht (by rcases hc with rfl|rfl|rfl <;> decide)
  intro q x r hq hx hr h
  have ha := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq
  have hpk : (adOf p).peek?=some c := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
  have hh := (peek_eq_head_of_corr hq).symm.trans (preprocess_peek_eq _ _ _ hp)
  have halt : ∀ y, GLit c q y → ScannerSurfCorr t y → GLit c q r → skipSep r=skipSep (surf i t) := by
    intro y hl hy hl'
    rw [surf_of_corr (prefix_input (.step path hn)) hy,glit_det hl hl']
  by_cases h1 : c='-'
  · subst c
    obtain ⟨y,hl,hy,hw⟩ := GrammarIndicatorReceipt.dash_native_receipt ha hpk hb
    exact halt y hl hy ((GrammarTapeDash.neutral_seek_dash h hx hh hw).resolve_left hr)
  by_cases h2 : c='?'
  · subst c
    obtain ⟨y,hl,hy,hw⟩ := GrammarIndicatorReceipt.question_native_receipt ha hpk hb
    exact halt y hl hy ((GrammarTapeQuestion.neutral_seek_question h hx hh hw).resolve_left hr)
  have he : c=':' := by grind
  subst c
  obtain ⟨y,hl,hy⟩ := GrammarColonReceipt.colon_native_receipt ha hpk hb
  have hf : (adOf p).inFlow=false := by
    simp [ScannerState.inFlow,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp,hz]
  have hw := GrammarFlowFollowFrontier.colon_candidate_block_blank (GrammarFlowFollowFrontier.colon_candidate hb) hf
  rw [peekAt_of_corr ha] at hw
  exact halt y hl hy ((GrammarTapeColonBlank.neutral_seek_colon h hx hh hw).resolve_left hr)

lemma inside {i : String} {s p t : ScannerState} {c : Char} {e : SurfPos} {out : Option ScannerState}
    (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) (ht : OwnedUntil i s e)
    (hnext : scanNextToken t=.ok out) : OwnedUntil i t e := by
  by_cases ha : Indicator s p c ∨ QuoteChar c ∨ ReturnProperty.Head c ∨ Selected i s p c e
  · exact covered path hf ht hp hn ha
  have hh : c ≠ '#' := by intro he; subst c; exact ReturnPlain.no_hash hp hn
  obtain ⟨src⟩ := owned_source_step_until path ht hf hp hh
  have hne : s.flowStack.toList.reverse ≠ [] := by
    intro he
    have hx := GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse)
      rfl (FlowEofLeaf.prefix_keys path).1
    simp [he,hf] at hx
  obtain ⟨hst,hps,hy,hcan,n,ctx,hctx,hg,hstop⟩ :=
    ReturnPlain.only_plain src.fragment hne (src.role.resolve_left hne) src.corr src.byte
      (fun h => ha (.inl h)) (fun h => ha (.inr (.inl h))) (fun h => ha (.inr (.inr (.inl h))))
  have rest := src.rest
  rw [←hst,←hps,hy] at rest
  rcases hctx with rfl|rfl
  · exact ReturnLookahead.replay_followed path hf hp src.corr hn hnext src.role src.phaseSync
      src.align src.explicitAlign (src.real hf) (src.fresh hf) rest src.delta src.explicitDelta hcan hg hstop
  · obtain ⟨u,_,hu,hout,_⟩ := ReturnKey.replay_key_until path hf hp src.corr
      (ReturnQuote.passed_floor hf hp hn) src.role src.phaseSync src.align src.explicitAlign
      (src.real hf) (src.fresh hf) rest src.delta src.explicitDelta hcan hg hstop (ReturnKey.passed_marker hf hp hn)
    rw [hu.run] at hn
    cases hn
    exact hout

lemma enter_here {i : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hz : s.flowLevel=0) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) (hc : c='[' ∨ c='{') (ht : OwnedCut i s) :
    OwnedCut i t := by
  obtain ⟨k,ht⟩ := unpack ht
  have hne := before_end (k:=k) path hn
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hpk0 : p.peekAt? 0=p.peek? := rfl
  have hf : p.inFlow=false := by
    simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hp,hz]
  have hs : scanNextToken_dispatchStructural p c = .ok none := by
    rcases hc with rfl|rfl <;>
      simp [scanNextToken_dispatchStructural,pure,Except.pure,hf,
        atDocumentStart,atDocumentEnd,hpk0,hpk]
  have hg : LandingGuards s p ∧ ContentGuards p := by
    unfold scanNextToken at hn
    simp only [hp,bind,Except.bind,pure,Except.pure,hs] at hn
    cases h1 : scanNextToken_checkDanglingNode s p with
    | error _ => simp [h1] at hn
    | ok a =>
      cases h2 : scanNextToken_checkFlowValueIndent s p with
      | error _ => simp [h1,h2] at hn
      | ok b =>
        cases h3 : scanNextToken_checkNoPendingDirectives p with
        | error _ => simp [h1,h2,h3] at hn
        | ok d =>
          cases h4 : scanNextToken_checkBareDocument p with
          | error _ => simp [h1,h2,h3,h4] at hn
          | ok f => exact ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
  have hchar : GrammarRoleFlowSeek.FlowChar c := by
    rcases hc with rfl|rfl <;> simp [GrammarRoleFlowSeek.FlowChar]
  obtain ⟨u,hr,_,hu⟩ := GrammarOwnedFlowUntil.accept_flow_until path ht hne hp hchar hg.1 hs hg.2
  rw [hr.run] at hn
  cases hn
  exact pack hu


/- Choose a compatible decomposition. An arbitrary tape can split a
   block plain scalar prematurely, so do not require every split to agree. -/
def Align (scanScalar : ScannerState → Except ScanError ScannerState) : Prop :=
  ∀ i, Member i → ∀ s p t c, ScanPrefix i s → s.flowLevel=0 → OwnedCut i s →
    scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken s=.ok (some t) →
    scanNextToken_dispatchContent (adOf p) c=.ok t → scanScalar (adOf p)=.ok t → ∀ out, scanNextToken t=.ok out →
    ∃ q x r k y v, ScannerSurfCorr p q ∧ skipSep x=q ∧ skipSep r≠q ∧ Neutral x r ∧
      Tape r ⟨[],k⟩ [] [] y v [false] [false] [] [] 0 true ∧ skipSep r=skipSep (surf i t)

def Scalars : Prop := Align scanPlainScalar ∧ Align scanBlockScalar

lemma at_scalar {i : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) (hno : c ≠ '[' ∧ c ≠ '{')
    (h : ∃ q x r k y v, ScannerSurfCorr p q ∧ skipSep x=q ∧ skipSep r≠q ∧ Neutral x r ∧
        Tape r ⟨[],k⟩ [] [] y v [false] [false] [] [] 0 true ∧ skipSep r=skipSep (surf i t)) : OwnedCut i t := by
  obtain ⟨q,x,r,k,y,v,_,_,_,_,hrest,halign⟩ := h
  have hz' := (ReturnLaw.return_law hp hn).mpr (.inl ⟨hz,hno⟩)
  have path' := ScanPrefix.step path hn
  have hstack' := zero_stack path' hz'
  have hsize := (GrammarLiveFlowKey.live_prefix path').explicitSize
  refine ⟨r,k,y,v,[false],[],[],#[],none,halign,Or.inl hstack',?_,Sync.zero hz',
    Aligned.seed hz',ExplicitAligned.seed hsize,?_,?_⟩
  · rwa [hstack']
  · simp [hstack']
  · simp [ScannerState.inFlow,hz']

def Landing (i : String) (p t : ScannerState) : Prop :=
    ∃ q x r k y v, ScannerSurfCorr p q ∧ skipSep x=q ∧ skipSep r≠q ∧ Neutral x r ∧
      Tape r ⟨[],k⟩ [] [] y v [false] [false] [] [] 0 true ∧ skipSep r=skipSep (surf i t)

def Gap (i : String) (s t : ScannerState) : Prop :=
  s.flowLevel=0 ∧ ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧
    scanNextToken_dispatchContent (adOf p) c=.ok t ∧
    (scanBlockScalar (adOf p)=.ok t ∨ scanPlainScalar (adOf p)=.ok t) ∧
    ¬ Landing i p t

lemma transport_unless_gap {i : String} {s t : ScannerState} {out : Option ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (ht : OwnedCut i s)
    (hn : scanNextToken s=.ok (some t)) (hnext : scanNextToken t=.ok out)
    (hgap : ¬ Gap i s t) : OwnedCut i t := by
  obtain ⟨p,c,hp,hkind⟩ := step_kind hn
  obtain ⟨k,hu⟩ := unpack ht
  have he := before_end (k:=k) path hn
  by_cases hz : s.flowLevel=0
  case neg =>
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    exact pack (inside path hf hp hn hu hnext)
  by_cases hop : c='[' ∨ c='{'
  · exact enter_here path hz hp hn hop ht
  have hno : c≠'[' ∧ c≠'{' := not_or.mp hop
  rcases hkind with ⟨rfl,_,_,hd⟩ | hmark | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hd⟩
  · apply at_zero path hz hp hn ht hno
    intro q x r hc hx hr hread
    have hpk := preprocess_peek_eq _ _ _ hp
    have hh := (peek_eq_head_of_corr hc).symm.trans hpk
    have hh' := (GrammarTapeDirective.neutral_seek_directive hread hx hh).resolve_left hr
    obtain ⟨m,hct,hend⟩ := GrammarTapeDirective.directive_receipt hh' hc hpk hd
    rw [surf_of_corr (prefix_input (.step path hn)) hct]
    exact hend.symm
  · exact marker hm.1 path hn hp hmark
  · have h0 : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp,hz]
    exact (hop (flow_dispatch_bracket hf h0)).elim
  · exact indicators path hz hp hn ht hi
  · have hct : scanNextToken_dispatchContent (adOf p) c=.ok t := hd.2.2
    by_cases hq : QuoteChar c
    · exact pack (preserve_owned_quote path hu he hp hq hn)
    by_cases ha : c='&'
    · subst c; exact pack (preserve_owned_anchor path hu he hp hn)
    by_cases hb : c='*'
    · subst c; exact pack (preserve_owned_alias path hu he hp hn)
    by_cases hg : c='!'
    · subst c; exact pack (preserve_owned_tag path hu he hp hn)
    have hdq : c≠'"' := fun hh => hq (.inl hh)
    have hsq : c≠'\'' := fun hh => hq (.inr hh)
    have hf : (adOf p).inFlow=false := by
      simp [ScannerState.inFlow,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp,hz]
    apply at_scalar path hz hp hn hno
    by_cases hl : c='|' ∨ c='>'
    · have hs : scanBlockScalar (adOf p)=.ok t := by
        rcases hl with rfl|rfl <;> cases hb' : scanBlockScalar (adOf p) <;>
          simp [scanNextToken_dispatchContent,hf,hb'] at hct <;> rw [hct]
      exact Classical.byContradiction (fun h => hgap ⟨hz,p,c,hp,hct,.inl hs,h⟩)
    · obtain ⟨h1,h2⟩ := not_or.mp hl
      have hs : scanPlainScalar (adOf p)=.ok t := by
        simp [scanNextToken_dispatchContent,ha,hb,hg,h1,h2,hdq,hsq] at hct
        split at hct
        · exact hct
        · cases hct
      exact Classical.byContradiction (fun h => hgap ⟨hz,p,c,hp,hct,.inr hs,h⟩)

lemma transport (h : Scalars) {i : String} {s t : ScannerState} {out : Option ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (ht : OwnedCut i s)
    (hn : scanNextToken s=.ok (some t)) (hnext : scanNextToken t=.ok out) : OwnedCut i t := by
  apply transport_unless_gap hm path ht hn hnext
  rintro ⟨hz,p,c,hp,hd,hs|hs,hl⟩
  · exact hl (h.2 i hm s p t c path hz ht hp hn hd hs out hnext)
  · exact hl (h.1 i hm s p t c path hz ht hp hn hd hs out hnext)

lemma covered_prefix (h : Scalars) {i : String} {s : ScannerState} {out : Option ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (hn : scanNextToken s=.ok out) : OwnedCut i s := by
  induction path generalizing out with
  | seed => exact cut_seed hm
  | step path hs ih => exact transport h hm path (ih hs) hs hn

lemma leaf33_of_scalars (h : Scalars) : IffGapCensus.ScansAt 33 := by
  apply GrammarDocumentEndCut.leaf33_from_document_cut
  intro i s hm path hn _
  obtain ⟨k,ht⟩ := unpack (covered_prefix h hm path hn)
  exact ⟨_,ht⟩

#print axioms leaf33_of_scalars
open L4YAML.Tests.Guards.ReturnGuards
open L4YAML.Tests.Guards.ReturnFrontier
open L4YAML.Tests.Guards.Section77Residual
open L4YAML.Tests.Guards.ReturnOneStep (NextAt)
open L4YAML.Tests.Guards.IffGapCensus

lemma prior_active {i : String} {s : ScannerState} (ht : OwnedCut i s) : Active i s := by
  obtain ⟨k,h⟩ := unpack ht
  exact .inr ⟨_,h⟩

lemma each (h : Scalars) (k : Nat) : ScansAt k ↔ AtActive k ∧ (k≠33 → NextAt k) := by
  constructor
  · intro hk
    refine ⟨((ReturnFrontier.each k).mp hk).1,?_⟩
    intro _ i hm s p t c d path _ _ hn _ _ _ e he hr
    exact hk i e (site_implies_refusal ⟨t,.step path hn,.inl hr⟩) he hm
  · rintro ⟨ha,hnext⟩ i e hs he hm
    obtain ⟨z,path,hr⟩ := refusal_local hs
    rcases hr with herr|⟨hn,hend⟩
    · have hk : k≠33 := fun h => FlowEofLeaf.step_no_flow_eof path herr (he.trans h)
      by_cases hz : Active i z
      · exact ha.1 hk i hm z e path hz he herr
      cases path with
      | seed => exact hz (.inl (scanSeed_depth0 i).1)
      | @step s t path hn =>
        obtain ⟨p,c,hp,_⟩ := step_kind hn
        have hb := classify path hp hn (prior_active (covered_prefix h hm path hn)) hz
        rcases missing_of_break hb with ⟨h0,hc,hw⟩|⟨d,hf,ht,hmu,hns⟩
        · exact hz (prior_active (enter_here path h0 hp hn hc (covered_prefix h hm path hn)))
        · exact hnext hk i hm s p z c d path hf hp hn ht hmu hns e he herr
    · have hzero : z.flowLevel=0 := by
        rcases prior_active (covered_prefix h hm path hn) with h|⟨_,ht⟩
        · exact h
        · exact GrammarDocumentEndCut.document_eof_closed path hn ht
      have hk := end_support hm path hzero hn hend
      rw [he] at hk
      exact ha.2 hk i hm z e path hzero he hn hend

lemma all34 (h : Scalars) : ScannerComplete ↔ Checks ∧
    ∀ k, k ∈ remainingScans → k≠33 → NextAt k := by
  rw [scanner_iff_remaining]
  constructor
  · exact fun hr => ⟨checks_needed hr,fun k hk => ((each h k).mp (hr k hk)).2⟩
  · rintro ⟨hc,hl⟩ k hk
    refine (each h k).mpr ⟨⟨hc.1 k hk,?_⟩,hl k hk⟩
    rintro (rfl|rfl)
    · exact hc.2.1
    · exact hc.2.2

#print axioms all34
end L4YAML.Tests.Guards.ReturnScalar
