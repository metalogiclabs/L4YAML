import ReturnOneStep
import GrammarSuccessPropertyUntil
import GrammarNativeSuccessAdvance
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
namespace L4YAML.Tests.Guards.ReturnBlock

lemma unpack {i : String} {s : ScannerState} (h : OwnedCut i s) :
    ∃ k, OwnedUntil i s ⟨[],k⟩ := by
  obtain ⟨q,k,h⟩ := h
  exact ⟨k,q,h⟩
lemma pack {i : String} {s : ScannerState} {k : Nat} (h : OwnedUntil i s ⟨[],k⟩) : OwnedCut i s := by
  obtain ⟨q,h⟩ := h
  exact ⟨q,k,h⟩

lemma seed_tail {i : String} {s : ScannerState} {q f : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hf : f.chars=[]) (hstart : skipSep q=skipSep (surf i s))
    (hb : Balanced false .quiet .any .any q f none) : OwnedCut i s := by
  obtain ⟨cs,k⟩ := f
  simp only at hf
  subst cs
  obtain ⟨u,b,ht,_,he⟩ := hb [] rfl (by simp) .mid trivial false [] trivial
  have he' : b=false := he
  subst b
  have hstack := zero_stack path hz
  have hsize := (GrammarLiveFlowKey.live_prefix path).explicitSize
  refine ⟨q,k,.mid,u,[false],[],[],#[],none,hstart,Or.inl hstack,?_,Sync.zero hz,
    Aligned.seed hz,ExplicitAligned.seed hsize,?_,?_⟩
  · rwa [hstack]
  · simp [hstack]
  · simp [ScannerState.inFlow,hz]

lemma marker {i : String} {s p t : ScannerState} {c : Char}
    (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) (h : scanNextToken s = .ok (some t))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c))) (hm : MarkerStep p t) : OwnedCut i t := by
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  obtain ⟨sq,hcq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
  have hin : p.input = i := (L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (prefix_input path)
  have hfb := forbidden_of_boundary hcq (hm.imp And.left And.left)
  obtain ⟨pre,hpq,_⟩ := hcq.input_prefix
  rcases hm with ⟨hat,rfl⟩ | ⟨hat,hok⟩
  · have hfl := start_marker_outside_flow h hpre hat
    have hz : (scanDocumentStart p).flowLevel = 0 := by
      simp [scanDocumentStart, L4YAML.Proofs.ScannerCorrectness.advanceN_preserves_flowLevel, ScannerState.emit,
        L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_flowLevel, hfl]
    obtain ⟨rest,hch,h0⟩ := L4YAML.Proofs.CouplingBridge.atDocumentStart_chars p sq hcq hat
    obtain ⟨f,hf,hmk⟩ := traceOf_marker m (hin ▸ hpq) ((hcq.line_col pre hpq).2.2.1 (hcq.col_eq ▸ h0)) hfb
    obtain ⟨sr,hde,hcr⟩ := L4YAML.Proofs.StructureProduction.scanDocumentStart_prod p sq hcq rest hch h0
    obtain ⟨cs,col⟩ := sq
    simp only at hch h0; subst hch h0
    cases hde
    rcases hmk with ⟨r,x,e,e',hq,hb,hc⟩ | ⟨r,x,e',hq,_⟩
    · obtain rfl : rest = r := by simpa using hq
      have ht := seq (explicitBody hb) (chain_spans hc)
      refine seed_tail (.step path h) hz hf ?_ ht
      · rw [surf_of_corr (prefix_input (.step path h)) hcr]
    · simp at hq
  · have hfl := L4YAML.Proofs.StepFacts.marker_outside_flow h hpre hat
    have hz : t.flowLevel = 0 := by
      rw [L4YAML.Proofs.ColFloor.scanDocumentEnd_shape hok]
      simp [L4YAML.Proofs.ScannerCorrectness.advanceN_preserves_flowLevel, ScannerState.emit,
        L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_flowLevel, hfl]
    obtain ⟨rest,hch,h0⟩ := L4YAML.Proofs.CouplingBridge.atDocumentEnd_chars p sq hcq hat
    obtain ⟨f,hf,hmk⟩ := traceOf_marker m (hin ▸ hpq) ((hcq.line_col pre hpq).2.2.1 (hcq.col_eq ▸ h0)) hfb
    obtain ⟨sr,hde,hcr⟩ := L4YAML.Proofs.StructureProduction.scanDocumentEnd_prod p sq hcq rest hch h0 t hok
    obtain ⟨cs,col⟩ := sq
    simp only at hch h0; subst hch h0
    cases hde
    rcases hmk with ⟨r,x,e,e',hq,_⟩ | ⟨r,x,e',hq,hb,hc⟩
    · simp at hq
    · obtain rfl : rest = r := by simpa using hq
      have ht := seq (oneSep (P:=.any) (.comments hb)) (chain_spans hc)
      refine seed_tail (.step path h) hz hf ?_ ht
      · rw [surf_of_corr (prefix_input (.step path h)) hcr]

lemma forget {m : Bool} {q r : SurfPos} {a : Action} (h : Read m q r a) : Neutral q r := by
  cases h with
  | sep h => exact .sep h
  | inlineSep h => exact .inlineSep h
  | indent h => exact .indent h
  | comments h => exact .comments h
  | lineComment h => exact .lineComment h
  | docPrefix h => exact .docPrefix h
  | directive h => exact .directive h
  | docStart h => exact .docStart h
  | docEnd h => exact .docEnd h
  | emptyNode h => exact .emptyNode h
  | plain h _ _ => exact .plain h
  | quotedSingle h he _ => exact .quotedSingle h he
  | quotedDouble h _ => exact .quotedDouble h
  | literal h he => exact .literal h he
  | folded h he => exact .folded h he
  | tag h he => exact .tag h he
  | anchor h => exact .anchor h
  | alias h _ => exact .alias h
  | dash h => exact .dash h
  | question h _ => exact .question h
  | colon h _ | gluedColon h => exact .colon h
  | comma h => exact .comma h

open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (PhaseAction)

/- Project the complete source tape at depth zero. An empty document
   prefix is transparent even if the next character is a directive. -/
lemma seek {s f q : SurfPos} {a b ps qs : List Bool} {u v : Role}
    {ls ex : List Origin} {floor : Nat} {lock : Bool}
    (h : Tape s f a b u v ps qs ls ex floor lock) (ha : a=[]) (hl : ls=[]) (he : ex=[])
    (hs : skipSep s=q) (hno : q.chars.head? ≠ some '[' ∧ q.chars.head? ≠ some '{') :
    (b=[] ∧ ps=qs ∧ skipSep f=q) ∨
    ∃ x r y, skipSep x=q ∧ skipSep r ≠ q ∧ Neutral x r ∧ Tape r f [] b y v ps qs [] [] floor lock := by
  induction h with
  | nil _ => exact .inl ⟨ha,rfl,hs⟩
  | @atom s m a b r u ps qs floor lock h _ hb _ _ =>
    subst_vars
    cases h with
    | neutral h hn hp =>
      have hh : _ := forget h
      have heq : ∀ {act p r u}, Need false u act → PhaseAction false act p r → r=p := by
        intro act p r u hn hp
        cases act <;> simp_all [Need,PhaseAction]
      have eq := heq hn hp
      subst_vars
      by_cases he : skipSep m = skipSep s
      · exact .inl ⟨rfl,rfl,he⟩
      · exact .inr ⟨_,_,_,rfl,he,hh,.nil hb⟩
    | seqOpen h _ | mapOpen h _ => cases h <;> simp [skipSep,skip] at hno
  | append _ hr ih1 ih2 =>
    rcases ih1 ha hl he hs with ⟨ha',heq,hs'⟩ | ⟨x,r,y,hx,hn,hval,ht⟩
    · rw [heq]
      exact ih2 ha' rfl rfl hs'
    · exact .inr ⟨x,r,y,hx,hn,hval,.append ht hr⟩
  | pending _ hn _ _ _ _ _ _ _ _ _ _ | explicitPending _ hn _ _ _ _ _ _ _ _ => exact (hn ha).elim
  | started => cases hl
  | explicitStarted => cases he

lemma at_zero {i : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) (ht : OwnedCut i s)
    (hno : c ≠ '[' ∧ c ≠ '{')
    (h : ∀ q x r, ScannerSurfCorr p q → skipSep x=q → skipSep r≠q → Neutral x r →
        skipSep r=skipSep (surf i t)) : OwnedCut i t := by
  obtain ⟨b,k,u,v,ps,ls,ex,ks,o,hq,_,htape,hphase,_⟩ := ht
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  obtain ⟨q,hc,hskip⟩ := land_skip hsp hp
  have hhash : c≠'#' := by intro he; subst c; exact ReturnPlain.no_hash hp hn
  have hland : skipSep b=q := by
    rw [hq,surf_of_corr (prefix_input path) hsp,hskip,prep_noncomment_stop hp hc hhash]
  have hhead := (peek_eq_head_of_corr hc).symm.trans (preprocess_peek_eq _ _ _ hp)
  have hstack := zero_stack path hz
  rw [hstack,Sync.zero_list hphase hz] at htape
  have hls : ls=[] := by
    cases he : ls with
    | nil => rfl
    | cons n ns => have hb := htape.erase.erase.live_bounds n (by simp [he]); simp at hb; omega
  have hex : ex=[] := by
    cases he : ex with
    | nil => rfl
    | cons n ns => have hb := htape.erase.explicit_bounds n (by simp [he]); simp at hb; omega
  rcases seek htape rfl hls hex hland (by simp [hhead,hno]) with ⟨_,_,he⟩|⟨x,r,y,hx,hr,hn',hrest⟩
  · rw [←he] at hhead; simp [skipSep,skip] at hhead
  have hz' := (ReturnLaw.return_law hp hn).mpr (.inl ⟨hz,hno⟩)
  have path' := ScanPrefix.step path hn
  have hstack' := zero_stack path' hz'
  have hsize := (GrammarLiveFlowKey.live_prefix path').explicitSize
  refine ⟨r,k,y,v,[false],[],[],#[],none,h q x r hc hx hr hn',Or.inl hstack',?_,Sync.zero hz',
    Aligned.seed hz',ExplicitAligned.seed hsize,?_,?_⟩
  · rwa [hstack']
  · simp [hstack']
  · simp [ScannerState.inFlow,hz']

#print axioms at_zero
end L4YAML.Tests.Guards.ReturnBlock
