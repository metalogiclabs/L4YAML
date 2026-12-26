import GrammarBlockPlainSource
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarAtomicCut
open L4YAML.Tests.Guards.GrammarZeroBody L4YAML.Tests.Guards.GrammarZeroStructural
open L4YAML.Tests.Guards.GrammarBlockScalarSuccess L4YAML.Tests.Guards.GrammarBlockPlainSource
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart
open L4YAML.Tests.Guards.GrammarOwnedUntil L4YAML.Tests.Guards.GrammarOwnedQuoteUntil
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Need Read Action)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (PhaseAction)
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBlockPlainReplay

lemma native_block_plain {p t : ScannerState} {c : Char}
    (hq : ¬ QuoteChar c) (ha : c≠'&') (hal : c≠'*') (htag : c≠'!')
    (hscalar : ¬ ScalarHeader c) (hd : scanNextToken_dispatchContent p c=.ok t) :
    canStartPlainScalarBool c (p.peekAt? 1) p.inFlow=true ∧ scanPlainScalar p=.ok t := by
  have hdq : c≠'"' := fun h => hq (.inl h)
  have hsq : c≠'\'' := fun h => hq (.inr h)
  have hli : c≠'|' := fun h => hscalar (.inl h)
  have hfo : c≠'>' := fun h => hscalar (.inr h)
  simp [scanNextToken_dispatchContent,ha,hal,htag,hdq,hsq,hli,hfo,bind,Except.bind,pure,Except.pure] at hd
  split at hd
  · rename_i h; exact ⟨h,hd⟩
  · cases hd

lemma plain_neutral_shape {q r : SurfPos} {a b ps rs : List Bool} {u v : Role} {c : Char} {nxt : Option Char}
    (h : Significant q r a b u v ps rs) (hz : a=[])
    (hbyte : q.chars.head?=some c) (hc : canStartPlainScalarBool c nxt false=true) :
    a=b ∧ ps=rs := by
  cases h with
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ =>
    cases h; simp at hbyte; subst c; simp [canStartPlainScalarBool,isIndicatorBool] at hc
  | neutral h hn hp hne hout =>
    subst a
    simp at hp hn
    cases h <;> simp [PhaseAction,Need] at hp hn <;> simp_all

lemma selected_body_free {i : String} {s p t : ScannerState} {c : Char} {b e z : SurfPos}
    (path : ScanPrefix i s) (ha : BodyActive i s b e z)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (src : UntilSourceStep i s p c e)
    (hstrict : SelectedProgress src.landing src.finish) : SForbiddenFree src.landing src.finish := by
  have hland := landing_eq path hp hs src
  have hle := selected_within src
  rcases ha.first_or_inside with hstart | hinside
  · rw [hland] at hstart
    have hfree : SForbiddenFree b e := by
      obtain ⟨ev,hb⟩ := ha.doc.body
      cases hb
      assumption
    rw [hstart]
    exact L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree.shorten hfree hle
  · rw [hland] at hinside
    have hin := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
    exact native_inside_free ha.doc hin src.corr hinside hstrict hle

/-- The remaining source-only plain contract: the implicit key's colon, or
a block node's source floor and actual termination witness. All continuation
folds and document exclusion are reconstructed, not supplied by a native
scanner verdict. -/
inductive SourcePlainReceipt (p : ScannerState) (q r : SurfPos) : Prop where
  | key : SNsPlainOneLine .blockKey q r → KeyFollow r → SourcePlainReceipt p q r
  | node {n : Nat} {ctx : YamlContext} {land : SurfPos} {hadWhite : Bool} :
      GrammarBlockPlainSource.BlockCtx ctx → SNsPlainMultiLine n ctx q r →
      (n : Int)>(adOf p).currentIndent → (max 0 ((adOf p).currentIndent+1)).toNat≤n →
      GStar SSWhite r land →
      (PlainStopOk false hadWhite land.chars ∨ PlainBreakStopOk n (max 0 ((adOf p).currentIndent+1)).toNat land) →
      (hadWhite=true → land.chars.length<r.chars.length) → SourcePlainReceipt p q r

lemma block_first_line_col {ctx : YamlContext} {q r : SurfPos} (h : SNsPlainOneLine ctx q r) : 1≤r.col := by
  cases h with
  | mk _ _ hf hs => exact steps_col (GStar.imp' (fun _ _ he => PStep.entry (n:=0) he) hs) (first_col hf)

lemma exact_plain_endpoint {p t : ScannerState} {q r : SurfPos}
    (hf : (adOf p).inFlow=false) (hcorr : ScannerSurfCorr (adOf p) q)
    (hfree : SForbiddenFree q r) (hprogress : SelectedProgress q r)
    (hs : scanPlainScalar (adOf p)=.ok t) (hreceipt : SourcePlainReceipt p q r) :
    ∃ land, GStar SSWhite r land ∧ ScannerSurfCorr t land := by
  have hm : ExactMarkerFree q := forbidden_head hfree hprogress
  have hdoc : (adOf p).col=0 → atDocumentBoundary (adOf p)=false := fun _ => boundary_false hcorr hm
  cases hreceipt with
  | key h hg => exact actual_block_key_plain_exact (n:=0) hf hcorr h hg hdoc hs
  | node hc hg hfloor hci hw hstop hwhite =>
    cases hg with
    | mk _ first hfirst hnext =>
      have hlen := L4YAML.Tests.Guards.GrammarDocumentEndCut.plain_one_strict hfirst
      obtain ⟨pre,hpre⟩ := L4YAML.Proofs.SurfaceSpan.snsPlainOneLine_suffix hfirst
      have hcol := block_first_line_col hfirst
      have hf' : SForbiddenFree _ r := hfree.restrict hpre.symm (by intro hz; omega)
      have hnext' := block_nextLines_exact hc hnext hcol hf'
      obtain ⟨u,_,hu,hcorr',_⟩ := scan_block_plain_exact (adOf p) hf hcorr (block_one_line_ok hc hfirst)
        hnext' hw hstop hwhite hdoc hfloor hci
      rw [hs] at hu
      cases hu
      exact ⟨_,hw,hcorr'⟩

theorem preserve_plain_at_source_receipt {i : String} {s p t : ScannerState} {c : Char} {b e z : SurfPos}
    (path : ScanPrefix i s) (ha : BodyActive i s b e z) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hd : scanNextToken_dispatchContent (adOf p) c=.ok t)
    (hq : ¬ QuoteChar c) (har : c≠'&') (hal : c≠'*') (htag : c≠'!') (hsc : ¬ ScalarHeader c)
    (src : UntilSourceStep i s p c e) (hstrict : SelectedProgress src.landing src.finish)
    (hreceipt : SourcePlainReceipt p src.landing src.finish) : OwnedUntil i t e := by
  obtain ⟨hcan,hplain⟩ := native_block_plain hq har hal htag hsc hd
  have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hadz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpz]
  have hflow : (adOf p).inFlow=false := by simp [ScannerState.inFlow,hadz]
  rw [hflow] at hcan
  have hstack := L4YAML.Tests.Guards.GrammarTapeMarker.zero_stack path hz
  have ⟨hstk,hphase⟩ := plain_neutral_shape src.fragment hstack src.byte hcan
  have hfree := selected_body_free path ha hp hs src hstrict
  have hcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update src.corr
  obtain ⟨land,hw,hct⟩ := exact_plain_endpoint hflow hcorr hfree hstrict hplain hreceipt
  have hzt : t.flowLevel=0 := (dispatchContent_preserves_flowLevel _ _ _ hd).trans hadz
  have hskip : skipSep src.finish=skipSep (surf i t) := by
    rw [surf_of_corr (prefix_input (.step path hs)) hct]; exact skipSep_ws.gstar_sswhite hw
  exact preserve_block_neutral path hz hp src hs hstk hphase rfl hzt hskip

def PlainSourceResidual : Prop :=
  ∀ i s p t c b e z, Member i → ScanPrefix i s → BodyActive i s b e z → s.flowLevel=0 →
    scanNextToken_preprocess s=.ok (some (p,c)) →
    ¬ QuoteChar c → c≠'&' → c≠'*' → c≠'!' → ¬ ScalarHeader c →
    scanNextToken_dispatchContent (adOf p) c=.ok t → scanNextToken s=.ok (some t) →
    ∀ src : UntilSourceStep i s p c e, SelectedProgress src.landing src.finish →
      SourcePlainReceipt p src.landing src.finish

theorem plain_from_source (H : PlainSourceResidual) : PlainResidual := by
  intro i s p t c b e z hm path ha hz hp hq har hal htag hsc hd hs
  have hhash : c≠'#' := by intro h; subst c; exact L4YAML.Tests.Guards.GrammarNativeSuccessAdvance.no_success_hash hp hs
  obtain ⟨src,hstrict⟩ := owned_source_step_before_end_block path ha.cut ha.before hp hhash
  exact preserve_plain_at_source_receipt path ha hz hp hs hd hq har hal htag hsc src hstrict
    (H i s p t c b e z hm path ha hz hp hq har hal htag hsc hd hs src hstrict)

theorem leaf33_from_source_owners (Howner : ScalarOwnerResidual) (Hp : PlainSourceResidual) :
    L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  leaf33_from_owner_and_plain Howner (plain_from_source Hp)

#print axioms preserve_plain_at_source_receipt
#print axioms leaf33_from_source_owners
end L4YAML.Tests.Guards.GrammarBlockPlainReplay
