import ReturnOutside
import ReturnSection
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
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.ReturnScalar
open L4YAML.Tests.Guards.ReturnImplicit
open L4YAML.Tests.Guards.FlowPlainExactMarker
namespace L4YAML.Tests.Guards.ReturnSelection

def Plain (p : ScannerState) (_c : Char) (q r : SurfPos) : Prop :=
  SForbiddenFree q r ∧
    ((∃ n, SNsPlain n .blockKey q r ∧ KeyFollow r) ∨
     ∃ n z hw, SNsPlain n .flowOut q r ∧ (n : Int)>p.currentIndent ∧
       GStar SSWhite r z ∧ (hw=true → z.chars.length < r.chars.length) ∧
       (PlainStopOk false hw z.chars ∨ ReturnRollback.Stop n (max 0 (p.currentIndent+1)).toNat z))

def Block (p : ScannerState) (c : Char) (q r : SurfPos) : Prop :=
  let n := (max 0 (p.currentIndent+1)).toNat
  (c='|' ∨ c='>') ∧
    ((SCLLiteral n q r ∧ BlockScalarEnd (SCLLiteral n) n q r) ∨
     (SCLFolded n q r ∧ BlockScalarEnd (SCLFolded n) n q r))

abbrev Scan := ScannerState → Except ScanError ScannerState
abbrev Source := ScannerState → Char → SurfPos → SurfPos → Prop

def Select (scan : Scan) (src : Source) : Prop :=
  ∀ i, Member i → ∀ s p t c, ScanPrefix i s → s.flowLevel=0 → OwnedCut i s →
    scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken s=.ok (some t) →
    scanNextToken_dispatchContent (adOf p) c=.ok t → scan (adOf p)=.ok t → ∀ out, scanNextToken t=.ok out →
    ∃ q r k y v, ScannerSurfCorr p q ∧ src (adOf p) c q r ∧
      Tape r ⟨[],k⟩ [] [] y v [false] [false] [] [] 0 true

def Replay (scan : Scan) (src : Source) : Prop :=
  ∀ {i s p t c q r}, ScanPrefix i s → s.flowLevel=0 →
    scanNextToken_preprocess s=.ok (some (p,c)) → scanNextToken s=.ok (some t) →
    scanNextToken_dispatchContent (adOf p) c=.ok t → scan (adOf p)=.ok t →
    ScannerSurfCorr p q → src (adOf p) c q r → Neutral q r ∧ skipSep r=skipSep (surf i t)

lemma align {scan : Scan} {src : Source} (h : Select scan src) (hr : Replay scan src) : Align scan := by
  intro i hm s p t c path hz cut hp hn hd hs out ho
  obtain ⟨q,r,k,y,v,hc,hsrc,ht⟩ := h i hm s p t c path hz cut hp hn hd hs out ho
  obtain ⟨hg,he⟩ := hr path hz hp hn hd hs hc hsrc
  have hhash : c≠'#' := by intro he; subst c; exact ReturnPlain.no_hash hp hn
  refine ⟨q,q,r,k,y,v,hc,prep_noncomment_stop hp hc hhash,?_,hg,ht,he⟩
  obtain ⟨b,hb⟩ := corr_of_prefix (.step path hn)
  have hin : t.input=p.input := (prefix_input (.step path hn)).trans
    ((L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)).symm
  have hlt := (corr_strict_suffix hc hb hin (prepared_offset_progress hp hn)).2
  have hle : (skipSep b).chars.length ≤ b.chars.length := (skip_suffix false b.chars b.col).length_le
  rw [he,surf_of_corr (prefix_input (.step path hn)) hb]
  intro eq
  rw [eq] at hle
  omega

lemma plain : Replay scanPlainScalar Plain := by
  intro i s p t c q r path hz hp hn _ hs hc hsrc
  have hf : (adOf p).inFlow=false := by
    simp [ScannerState.inFlow,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp,hz]
  have ha := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hc
  rcases hsrc with ⟨hfree,⟨n,hg,hfoll⟩|⟨n,z,hw,hg,hfloor,hwhite,hhw,hstop⟩⟩
  · have hd := boundary_false ha (forbidden_head hfree (GrammarDocumentEndCut.plain_strict_any hg))
    obtain ⟨z,hw,hz',_⟩ := key_endpoint hf ha hg hfoll (fun _ => hd) hs
    refine ⟨.plain hg,?_⟩
    rw [surf_of_corr (prefix_input (.step path hn)) hz']
    exact gstar_sswhite_skip hw
  · obtain ⟨u,_,hu,hz',_⟩ := ReturnOutside.outside_scalar _ hf ha hg hwhite hw hhw hstop hfloor hfree
    rw [hu] at hs
    cases hs
    refine ⟨.plain hg,?_⟩
    rw [surf_of_corr (prefix_input (.step path hn)) hz']
    exact gstar_sswhite_skip hwhite

lemma block : Replay scanBlockScalar Block := by
  intro i s p t c q r path hz hp hn hd _ hc hsrc
  obtain ⟨hchar,hg⟩ := hsrc
  obtain ⟨rr,hcr⟩ := corr_of_prefix (.step path hn)
  have hc' : ScannerSurfCorr (adOf p) q := by
    unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hpk : (adOf p).peek? = some c := by
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
    unfold adOf; split <;> exact hpk
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp (bundle_of_prefix path).base
  have hb' : L4YAML.Proofs.IndentStackBase.SentinelBase (adOf p) := by
    unfold adOf; split <;> exact hb
  have hlo := currentIndent_ge_of_base hb' hc'
  have hstop' := dispatchContent_blockScalar_at hc' hcr hpk hchar hlo hd
  rcases hg with ⟨h,hend⟩|⟨h,hend⟩
  · refine ⟨.literal h hend,?_⟩
    obtain ⟨z,he,_,hcom⟩ := hend
    rw [he] at hstop'
    cases hstop'
    rw [surf_of_corr (prefix_input (.step path hn)) hcr]
    exact (sslComments_skip hcom).symm
  · refine ⟨.folded h hend,?_⟩
    obtain ⟨z,he,_,hcom⟩ := hend
    rw [he] at hstop'
    cases hstop'
    rw [surf_of_corr (prefix_input (.step path hn)) hcr]
    exact (sslComments_skip hcom).symm

lemma scalars (hp : Select scanPlainScalar Plain) (hb : Select scanBlockScalar Block) : Scalars :=
  ⟨align hp plain,align hb block⟩

lemma leaf33 (hp : Select scanPlainScalar Plain) (hb : Select scanBlockScalar Block) :
    IffGapCensus.ScansAt 33 := leaf33_of_scalars (scalars hp hb)
#print axioms plain
#print axioms block
#print axioms leaf33
end L4YAML.Tests.Guards.ReturnSelection

namespace L4YAML.Tests.Guards.ReturnSelection
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.Section77Residual
open L4YAML.Tests.Guards.ReturnGuards

/- Only the step immediately before a refusal must be covered. The state
   raising the error need not admit a successful next step. -/
def Window (k : Nat) : Prop :=
  (k ≠ 33 → ∀ i, Member i → ∀ s e, ScanPrefix i s → OwnedCut i s →
    ScanError.ctorIdx e=k →
    (scanNextToken s ≠ .error e ∧
     ∀ t, scanNextToken s=.ok (some t) → scanNextToken t ≠ .error e)) ∧
  (k=22 ∨ k=36 → ∀ i, Member i → ∀ s e, ScanPrefix i s → OwnedCut i s →
    ScanError.ctorIdx e=k → scanNextToken s=.ok none → ¬ EndError s e)

lemma each (hp : Select scanPlainScalar Plain) (hb : Select scanBlockScalar Block)
    (k : Nat) : ScansAt k ↔ Window k := by
  constructor
  · intro h
    constructor
    · intro _ i hm s e path _ he
      exact ⟨fun hx => h i e (site_implies_refusal ⟨s,path,.inl hx⟩) he hm,
        fun t hn hx => h i e (site_implies_refusal ⟨t,.step path hn,.inl hx⟩) he hm⟩
    · intro _ i hm s e path _ he hn hx
      exact h i e (site_implies_refusal ⟨s,path,.inr ⟨hn,hx⟩⟩) he hm
  · intro h i e hr he hm
    obtain ⟨s,path,hx⟩ := refusal_local hr
    rcases hx with hx|⟨hn,hx⟩
    · have hk : k≠33 := fun eq => FlowEofLeaf.step_no_flow_eof path hx (he.trans eq)
      cases path with
      | seed => exact (h.1 hk i hm _ e .seed (cut_seed hm) he).1 hx
      | step path hn =>
        exact (h.1 hk i hm _ e path (covered_prefix (scalars hp hb) hm path hn) he).2 _ hn hx
    · have ht := covered_prefix (scalars hp hb) hm path hn
      obtain ⟨_,hu⟩ := unpack ht
      have hz := GrammarDocumentEndCut.document_eof_closed path hn hu
      have hk := end_support hm path hz hn hx
      rw [he] at hk
      exact h.2 hk i hm s e path ht he hn hx

lemma windows (hp : Select scanPlainScalar Plain) (hb : Select scanBlockScalar Block) :
    Section77 ↔ ∀ k, k ∈ remainingScans → Window k := by
  rw [section77_iff_scanner UniversalShape27.shape27 UniversalParserPaid.shapeAt_28
    CompleteParserCensus.shapeAt_30 CompleteParserCensus.shapeAt_36
    UniversalParserPaid.shapeAt_41 KeyContentComplete.traceAll_universal,scanner_iff_remaining]
  exact ⟨fun h k hk => (each hp hb k).mp (h k hk), fun h k hk => (each hp hb k).mpr (h k hk)⟩
#print axioms windows
end L4YAML.Tests.Guards.ReturnSelection
