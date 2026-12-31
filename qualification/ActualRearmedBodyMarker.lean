import ActualBlockTopLanding
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.PendingKeySound
open L4YAML.Proofs.PendingKeysStable
open L4YAML.Tests.Guards.PendingLineOrigin
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.CompletedParkFacts
open L4YAML.Tests.Guards.CompletedGapRefutation
open L4YAML.Tests.Guards.CompletedDanglingColon
open L4YAML.Tests.Guards.DanglingStepCases
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.ActualBlockTopLanding
namespace L4YAML.Tests.Guards.ActualRearmedBodyMarker

lemma body_completed_park_all_columns {input : String} {s p q : ScannerState} {c : Char} {raw : Array PT}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q)
    (hf : p.inFlow = false) (hnotdoc : (adOf p).col = 0 → atDocumentBoundary (adOf p) = false) (hnic : p.needIndentCheck = false)
    (hna : c ≠ '&') (hnt : c ≠ '!')
    (hs : scan input = .ok raw) (hd : danglingNodePos? q ≠ none) :
    CompletedPark q ∧ q.simpleKey.pos = p.simpleKey.pos ∧
      q.simpleKey.tokenIndex = p.simpleKey.tokenIndex ∧ q.simpleKey.possible = p.simpleKey.possible := by
  have hqpath : ScanPrefix input q := .step path hstep
  have hpk := preprocess_peek_eq s p c hpre
  have hadpk : (adOf p).peek? = some c := by unfold adOf; split <;> exact hpk
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hadcol : (adOf p).col = p.col := by unfold adOf; split <;> rfl
  have hadnic : (adOf p).needIndentCheck = false := by unfold adOf; split <;> exact hnic
  have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hqf : q.inFlow = false := by
    unfold ScannerState.inFlow at hadf ⊢
    rwa [dispatchContent_preserves_flowLevel _ _ _ h]
  have hnbs : ¬ (c = '|' ∨ c = '>') := by
    intro hb
    exact armed_dangling_impossible hqpath hs hd (dispatchContent_blockScalar_ska hb h)
  obtain ⟨hpos,hidx,hposs,hska⟩ := content_keeps_pos_index_ska h
    (fun e => hnbs (.inl e)) (fun e => hnbs (.inr e))
  rw [hadsk] at hpos hidx hposs
  have hqn := dispatchContent_needIndentCheck_false h hna hnt (fun e => hnbs (.inl e)) (fun e => hnbs (.inr e)) hadnic
  have hqcol : 0 < q.col := by
    rcases dispatchContent_arm_or_col_any hadf hadpk hnotdoc h with hh | hh
    · rw [hska] at hh; cases hh.1
    · exact hh
  have hcur := L4YAML.Proofs.CursorReplay.cursorInv_of_prefix hqpath
  have hrest := dispatchContent_restNodeStop hadf hna hnt hcur.1.1 h
  have rest := hrest.resolve_left (by omega)
  obtain ⟨t,ht,htok⟩ := dispatchContent_tokens_push h hna hnt
  have hreal : t ≠ .placeholder := by
    intro he; rw [he] at ht; cases ht
  have hcomplete : t.completesFlowValue = true := by
    cases t <;> simp_all [YamlToken.isNodeBody,YamlToken.completesFlowValue]
  have hlast : lastRealTokenVal? q.tokens = some t := by
    apply lastRealTokenVal_of_last_nonph q.tokens (adOf p).tokens.size ⟨(adOf p).currentPos,t,(adOf p).currentPos⟩
    · simp [htok]
    · simp [htok]
    · exact hreal
  have hrr : LastTokenReal q.tokens := by rw [htok]; exact lastTokenReal_push hreal
  exact ⟨⟨hqf,hqcol,hqn,hska,hrr,⟨t,hlast,hcomplete⟩,rest⟩,hpos,hidx,hposs⟩


lemma completed_gap_is_key {input : String} {s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (hs : scan input = .ok raw)
    (hpark : CompletedPark s) (hd : danglingNodePos? s ≠ none)
    (hkey : s.simpleKey.possible = true)
    (hoff : s.simpleKey.pos.offset < s.offset)
    (hmark : NoMarkAt s s.simpleKey.pos.line)
    (hbound : s.simpleKey.tokenIndex+1 < s.tokens.size)
    : raw[s.simpleKey.tokenIndex+1]!.val = .key := by
  obtain ⟨hf,hcol,hnic,hska,hr,⟨t,ht,htc⟩,hrest⟩ := hpark
  obtain ⟨p,q,c,hpre,hstep,hflag⟩ := dangling_must_continue path hs hd
  obtain ⟨hline,hc,htok,hind,hsk,hpf⟩ := dangling_stale_landing path hstep hpre hf hcol hnic hska hr hd
  obtain ⟨rfl,hval⟩ := completed_rest_stop_next_colon path hstep hpre hf hcol hnic hska hr hd ht htc hrest
  have hpm := ready_no_mark_explicit path hpre hpf hmark
  have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hadek : (adOf p).explicitKeyLine = p.explicitKeyLine := by unfold adOf; split <;> rfl
  have hado : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hpf
  have hposs : (adOf p).simpleKey.possible = true := by rw [hadsk,hsk]; exact hkey
  have hpo : (adOf p).simpleKey.pos.offset < (adOf p).offset := by
    rw [hadsk,hsk,hado]
    have := preprocess_offset_ge s p ':' hpre
    omega
  have hmark' : (adOf p).explicitKeyLine ≠ some (adOf p).simpleKey.pos.line := by
    rw [hadek,hadsk,hsk]
    exact hpm
  have hclear := no_mark_clear_keeps hposs hpo hmark'
  have hb : (adOf p).simpleKey.tokenIndex+1 < (adOf p).tokens.size := by
    rw [hadsk,hsk,hadtok,htok]; exact hbound
  have hqkey := resolved_key_token hval hadf hclear hb
  rw [hadsk,hsk] at hqkey
  have hqpath : ScanPrefix input q := .step path hstep
  obtain ⟨remaining,hscan⟩ := actual_scan_suffix hqpath hs
  obtain ⟨end_,E,hpath,hnstep,hraw,hE⟩ := scanLoop_end _ _ _ hqpath hscan
  -- scanLoop_end gives the final scanner state; recover its tail from
  -- determinism and the strictly increasing token/offset path.
  have hprefix : end_.tokens.toList <+: raw.toList := ⟨E,hraw.symm⟩
  have htail : L4YAML.Tests.Guards.FrozenBlockPrefix.Tail q end_ := by
    rcases L4YAML.Tests.Guards.ScannerOrder.prefix_comparable hqpath hpath with he | he
    · exact he.tail
    · cases he with
      | refl => exact .refl
      | cons he _ => rw [hnstep] at he; cases he
  have he := exact_trans (tail_exact hqpath htail).2 (prefix_exact hprefix)
  let i := s.simpleKey.tokenIndex+1
  have hi : i < q.tokens.size := by
    by_cases hh : i < q.tokens.size
    · exact hh
    · rw [Array.getElem?_eq_none (by omega : q.tokens.size ≤ s.simpleKey.tokenIndex+1)] at hqkey
      cases hqkey
  have hir : i < raw.size := by obtain ⟨hsize,_⟩ := he; omega
  have hv : q.tokens[i].val = .key := by
    change q.tokens[i]? = _ at hqkey
    rw [Array.getElem?_eq_getElem hi] at hqkey
    rw [Option.some.inj hqkey]
  change raw[i]!.val = .key
  rw [getElem!_pos raw i hir]
  rcases he.2 i hi with hsame | ⟨hph,_⟩
  · rw [hsame]; exact hv
  · rw [hv] at hph; cases hph

/-- A successful scan's newly reserved key after a completed block node
is eventually filled, provided no explicit-key mark already owns its
line. No grammar-side frame premise is required, including col 0. -/
theorem rearmed_body_resolves_key {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true)
    (hAmp : c ≠ '&') (hTag : c ≠ '!')
    (hmark : NoMarkAt q p.line) :
    raw[p.simpleKey.tokenIndex+1]!.val = .key := by
  obtain ⟨hd,hcol,hwidth,hidx,hsize,hpos⟩ :=
    rearmed_body_dangling_actual path hf hn hpre hstep hG hC ha hAmp hTag
  have hdn : danglingNodePos? q ≠ none := by rw [hd]; simp
  have hpflow : p.flowLevel = 0 := by rwa [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre]
  have hnf : p.inFlow = false := by simp [ScannerState.inFlow,hpflow]
  have hnic := preprocess_nic_false_of_noflow _ _ _ hpre hnf
  obtain ⟨hpark,hkp,hki,hkposs⟩ :=
    body_completed_park_all_columns path hstep hpre hC.2.2 hnf hC.2.1 hnic hAmp hTag hraw hdn
  have hposs := (topLanding_rearmed path hf hstep hpre hG.1 hn ha).2.2.2.1
  have hqpath := ScanPrefix.step path hstep
  have hadp : (adOf p).peek? = some c := by
    have he := preprocess_peek_eq s p c hpre
    unfold adOf; split <;> exact he
  have hnotdoc : ((adOf p).col == 0 && atDocumentBoundary (adOf p)) = false := by
    by_cases h : (adOf p).col = 0
    · simp [h,hC.2.1 h]
    · simp [h]
  have hOff := dispatchContent_offset_gt (adOf p) q c
    (L4YAML.Proofs.ScalarWalkColFloor.peek_some_lt hadp) hadp hnotdoc hC.2.2
  have hado : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
  rw [hado] at hOff
  have hqo : q.simpleKey.pos.offset < q.offset := by rw [hkp,hpos]; exact hOff
  have hqmark : NoMarkAt q q.simpleKey.pos.line := by rw [hkp,hpos]; exact hmark
  have hbound : q.simpleKey.tokenIndex+1 < q.tokens.size := by
    obtain ⟨t,ht,htok⟩ := dispatchContent_tokens_push hC.2.2 hAmp hTag
    have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
    rw [hki,htok,hadt,Array.size_push]; omega
  have hh := completed_gap_is_key hqpath hraw hpark hdn (hkposs.trans hposs) hqo hqmark hbound
  rwa [hki] at hh

/-- A later-line sibling has no pre-existing explicit mark at its
landing line: the content arm transports marks only. This removes the
last mark hypothesis for the strict later-line case. -/
theorem rearmed_body_later_line_key {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true)
    (hAmp : c ≠ '&') (hTag : c ≠ '!') (hline : s.line < p.line) :
    raw[p.simpleKey.tokenIndex+1]!.val = .key := by
  have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
  have hmark := (no_future_mark path hline).transport
    ((content_marks hC.2.2).trans (had.trans (preprocess_marks hpre)))
  exact rearmed_body_resolves_key path hraw hf hn hpre hstep hG hC ha hAmp hTag hmark

#print axioms rearmed_body_later_line_key
#print axioms completed_gap_is_key
#print axioms rearmed_body_resolves_key
end L4YAML.Tests.Guards.ActualRearmedBodyMarker
