import ReturnScalar
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.ReturnScalar
namespace L4YAML.Tests.Guards.ReturnImplicit

def Outside (c : YamlContext) := c=.blockKey ∨ c=.flowOut

lemma safe_block_bool {c : YamlContext} {ch : Char} (hc : Outside c)
    (h : isNsPlainSafe c ch) : isPlainSafeBool ch false = true := by
  apply (isPlainSafe_iff ch false).2
  rcases hc with rfl | rfl
  all_goals exact ⟨h.2.1,h.1,h.2.2⟩

lemma block_first_ok {c : YamlContext} {s m : SurfPos} (hc : Outside c)
    (h : SNsPlainFirst c s m) : PlainFirstOk false s m := by
  cases h with
  | nonIndicator ch rest col hs hi =>
    exact .nonIndicator ch rest col (safe_block_bool hc hs) (Bool.eq_false_iff.mpr
      (fun h => hi ((isIndicator_iff ch).mp h)))
  | dashSafe ch rest col hs => exact .indicator '-' ch rest col (Or.inl rfl) (safe_block_bool hc hs)
  | colonSafe ch rest col hs => exact .indicator ':' ch rest col (Or.inr (Or.inr rfl)) (safe_block_bool hc hs)
  | questionSafe ch rest col hs => exact .indicator '?' ch rest col (Or.inr (Or.inl rfl)) (safe_block_bool hc hs)

lemma block_char_ok {c : YamlContext} {b : Bool} {s m : SurfPos} (hc : Outside c)
    (h : SNsPlainChar c s m) : PlainCharOk false b s m := by
  cases h with
  | safe ch rest col hs hn hh => exact .safe b ch rest col (safe_block_bool hc hs) hn hh
  | colonSafe p ch rest col hs => exact .colonSafe b ch rest col (safe_block_bool hc hs)

lemma block_entry_ok {c : YamlContext} {s m : SurfPos} (hc : Outside c)
    (h : SNbNsPlainInLineEntry c s m) (hcol : 1 ≤ s.col) : PlainEntryOk false s m := by
  cases h with
  | mk _ _ hw hch =>
    cases hw with
    | nil => exact .noWhite _ _ (block_char_ok hc hch)
    | cons _ _ _ hn hr => exact .white _ _ _ (.mk _ _ _ hn hr) (block_char_ok hc hch)
  | hash _ hl =>
    cases hl
    exact .noWhite _ _ (.hash _ _ (by simp at hcol; omega))

lemma block_entries_ok {c : YamlContext} {s m : SurfPos} (hc : Outside c)
    (h : GStar (SNbNsPlainInLineEntry c) s m) (hcol : 1 ≤ s.col) :
    GStar (PlainEntryOk false) s m := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ h1 _ ih =>
    exact .cons _ _ _ (block_entry_ok hc h1 hcol) (ih (pstep_col (PStep.entry (n := 0) h1)))

lemma block_one_line_ok {c : YamlContext} {s m : SurfPos} (hc : Outside c)
    (h : SNsPlainOneLine c s m) : PlainOneLineOk false s m := by
  cases h with
  | mk _ _ hf hs => exact .mk _ _ _ (block_first_ok hc hf) (block_entries_ok hc hs (first_col hf))

lemma colon_stop {p : SurfPos} (h : colonAt p=true) : PlainStopOk false false p.chars := by
  obtain ⟨xs,k⟩ := p
  cases xs with
  | nil => cases h
  | cons x xs =>
    by_cases he : x=':'
    · subst x
      cases xs with
      | nil => simp [PlainStopOk]
      | cons y ys =>
        simp [colonAt] at h
        simp [PlainStopOk,isBlankBool,isWhiteSpaceBool,isLineBreakBool,
          isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool]
        grind
    · simp [colonAt,he] at h

/- For an implicit key the colon is the exact stop certificate.
   The scanner's block indentation and the grammar index can differ. -/
lemma key_endpoint {s t : ScannerState} {q m : SurfPos} {n : Nat}
    (hf : s.inFlow=false) (hc : ScannerSurfCorr s q)
    (hg : SNsPlain n .blockKey q m) (hfollow : KeyFollow m)
    (hdoc : s.col=0 → atDocumentBoundary s=false)
    (hn : scanPlainScalar s=.ok t) :
    ∃ p, GStar SSWhite m p ∧ ScannerSurfCorr t p ∧ colonAt p=true := by
  obtain ⟨p,hsep,hcol⟩ := hfollow
  have hw := GOpt_sepInLine_to_gstar hsep
  have hd := block_one_line_ok (.inl rfl) (show SNsPlainOneLine .blockKey q m from hg)
  have hs := colon_stop hcol
  rw [←hf] at hd
  have hs' : PlainStopOk s.inFlow false p.chars := by rwa [hf]
  obtain ⟨u,_,hu,hh,_⟩ := scanPlainScalar_accepts s hc hd hw hs' (by simp) hdoc
  rw [hu] at hn
  cases hn
  exact ⟨_,hw,hh,hcol⟩

#print axioms key_endpoint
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

lemma key_align {i : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) (hs : scanPlainScalar (adOf p)=.ok t)
    {q m : SurfPos} {n k : Nat} {y v}
    (hc : ScannerSurfCorr p q) (hg : SNsPlain n .blockKey q m) (hf : KeyFollow m)
    (hdoc : (adOf p).col=0 → atDocumentBoundary (adOf p)=false)
    (ht : Tape m ⟨[],k⟩ [] [] y v [false] [false] [] [] 0 true) :
    ∃ q x r k y v, ScannerSurfCorr p q ∧ skipSep x=q ∧ skipSep r≠q ∧ Neutral x r ∧
      Tape r ⟨[],k⟩ [] [] y v [false] [false] [] [] 0 true ∧ skipSep r=skipSep (surf i t) := by
  have hb : (adOf p).inFlow=false := by
    simp [ScannerState.inFlow,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp,hz]
  obtain ⟨z,hw,hz',_⟩ := key_endpoint hb
    (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hc) hg hf hdoc hs
  have hhash : c≠'#' := by intro he; subst c; exact ReturnPlain.no_hash hp hn
  refine ⟨q,q,m,k,y,v,hc,prep_noncomment_stop hp hc hhash,?_,.plain hg,ht,?_⟩
  · intro he
    have hlt := GrammarDocumentEndCut.plain_strict_any hg
    have hle := (skip_suffix false m.chars m.col).length_le
    change (skipSep m).chars.length ≤ m.chars.length at hle
    rw [he] at hle
    omega
  · rw [surf_of_corr (prefix_input (.step path hn)) hz']
    exact gstar_sswhite_skip hw
#print axioms key_align
end L4YAML.Tests.Guards.ReturnImplicit
