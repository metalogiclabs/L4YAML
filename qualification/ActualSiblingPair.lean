import ResolvedSiblingPair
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
open L4YAML.Tests.Guards.ActualRearmedBodyMarker
open L4YAML.Tests.Guards.ResolvedSiblingPair
open L4YAML.Tests.Guards.ActualBlockLineStart
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.FrozenBlockPrefix
namespace L4YAML.Tests.Guards.ActualSiblingPair
lemma completed_gap_is_pair {input : String} {s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (hs : scan input = .ok raw)
    (hpark : CompletedPark s) (hd : danglingNodePos? s ≠ none)
    (hkey : s.simpleKey.possible = true)
    (hoff : s.simpleKey.pos.offset < s.offset)
    (hmark : NoMarkAt s s.simpleKey.pos.line)
    (hbound : s.simpleKey.tokenIndex+1 < s.tokens.size)
    (hlevel : (s.simpleKey.pos.col : Int) ≤ s.currentIndent) :
    raw[s.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[s.simpleKey.tokenIndex+1]? = some ⟨s.simpleKey.pos,.key,s.simpleKey.pos⟩ := by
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
  have hpc : (adOf p).currentIndent = s.currentIndent := by
    unfold ScannerState.currentIndent
    have he : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
    rw [he,hind]
  have hlevel' : ((adOf p).simpleKey.pos.col : Int) ≤ (adOf p).currentIndent := by
    rw [hadsk,hsk,hpc]; exact hlevel
  have hpp : SimpleKeyPlaceholderInv (adOf p) := by
    have hp := (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre (fn_inv_of_prefix path).2.2).1
    unfold adOf; split <;> exact hp
  obtain ⟨hi,_,hph,_⟩ := hpp hposs
  have hph' : (adOf p).tokens[(adOf p).simpleKey.tokenIndex]?.any (·.val = .placeholder) = true := by
    rw [Array.getElem?_eq_getElem hi]
    simp [hph hi]
  have hF := L4YAML.Proofs.FlowSync.FlowSync_preprocess _ _ _ hpre
    (L4YAML.Proofs.IndentReplay.repInv_of_prefix path).2
  have hstack : (adOf p).simpleKeyStack = #[] := by
    have h := L4YAML.Proofs.BlockBalance.stack_empty hF hpf
    unfold adOf; split <;> exact Array.eq_empty_of_size_eq_zero h
  have hqpath : ScanPrefix input q := .step path hstep
  obtain ⟨remaining,hscan⟩ := actual_scan_suffix hqpath hs
  have hh := final_same_level_pair hqpath hscan hval hadf hstack hclear hlevel' hb hph'
  rw [hadsk,hsk] at hh
  exact hh
theorem rearmed_body_resolves_pair {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true)
    (hAmp : c ≠ '&') (hTag : c ≠ '!')
    (hmark : NoMarkAt q p.line) :
    raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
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
  have hlevel : (q.simpleKey.pos.col : Int) ≤ q.currentIndent := by
    have hI := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hC.2.2
    have hA : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
    have hcur : q.currentIndent = p.currentIndent := by
      unfold ScannerState.currentIndent; rw [hI,hA]
    rw [hkp,hpos,hcur]
    change (p.col : Int) ≤ p.currentIndent
    rw [hcol]
    omega
  have hh := completed_gap_is_pair hqpath hraw hpark hdn (hkposs.trans hposs) hqo hqmark hbound hlevel
  rwa [hki,hkp] at hh


theorem rearmed_body_later_line_pair {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true)
    (hAmp : c ≠ '&') (hTag : c ≠ '!') (hline : s.line < p.line) :
    raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
  have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
  have hmark := (no_future_mark path hline).transport
    ((content_marks hC.2.2).trans (had.trans (preprocess_marks hpre)))
  exact rearmed_body_resolves_pair path hraw hf hn hpre hstep hG hC ha hAmp hTag hmark

theorem rearmed_body_from_line_start_pair {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true)
    (hAmp : c ≠ '&') (hTag : c ≠ '!') (hzero : s.col = 0) :
    raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
  obtain ⟨p',c',n,hpre',hp,_⟩ := actual_halves path hstep
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  have hline := hp.line
  by_cases h : s.line < p.line
  · exact rearmed_body_later_line_pair path hraw hf hn hpre hstep hG hC ha hAmp hTag h
  · have he : s.line = p.line := by omega
    have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
    have hM : NoMarkAt s p.line := by rw [←he]; exact no_mark_current_line_at_zero path hzero
    exact rearmed_body_resolves_pair path hraw hf hn hpre hstep hG hC ha hAmp hTag
      (hM.transport ((content_marks hC.2.2).trans (had.trans (preprocess_marks hpre))))

/-- Any prepared token array on a successful scanner path embeds in the
final raw token stream, with only the known reservation writes possible. -/
lemma prepared_final_slots {input : String} {raw : Array PT} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : scan input = .ok raw)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) : ExactSlots p.tokens raw := by
  have hqpath : ScanPrefix input q := .step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hs
  obtain ⟨end_,E,hpath,hnstep,hraw,hE⟩ := scanLoop_end _ _ _ hqpath hscan
  have htail : Tail q end_ := by
    rcases L4YAML.Tests.Guards.ScannerOrder.prefix_comparable hqpath hpath with he | he
    · exact he.tail
    · cases he with
      | refl => exact .refl
      | cons he _ => rw [hnstep] at he; cases he
  exact exact_slots_at_property path hstep hpre htail ⟨E,hraw.symm⟩

/-- At a rearmed ordinary sibling, the previous complete node is followed
by a real block close or the real same-level key, never a spurious opener.
Both facts are derived from the actual final scanner output. -/
theorem rearmed_body_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true)
    (hAmp : c ≠ '&') (hTag : c ≠ '!')
    (hline : s.line < p.line ∨ s.col = 0) :
    raw[s.tokens.size]?.any (·.val = .blockEnd) = true ∨
    (raw[s.tokens.size]?.any (·.val = .placeholder) = true ∧
      raw[s.tokens.size+1]?.any (·.val = .key) = true) := by
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre,hf]
    rfl
  obtain ⟨E,hT,hE,hposs,hidx,hpos⟩ := fresh_block_slots hpre hnf ha
  cases E with
  | nil =>
    simp at hidx
    have hpair := hline.elim
      (rearmed_body_later_line_pair path hraw hf hn hpre hstep hG hC ha hAmp hTag)
      (rearmed_body_from_line_start_pair path hraw hf hn hpre hstep hG hC ha hAmp hTag)
    rw [hidx] at hpair
    exact .inr ⟨hpair.1,by simp [hpair.2]⟩
  | cons e E =>
    have hsize := congrArg List.length hT
    simp at hsize
    have hi : s.tokens.size < p.tokens.size := by omega
    have hslots := prepared_final_slots path hraw hpre hstep
    have hir : s.tokens.size < raw.size := by have := hslots.1; omega
    have ht : p.tokens[s.tokens.size]? = some e := by
      rw [←Array.getElem?_toList,hT,List.append_assoc,List.getElem?_append_right (by simp)]
      simp
    rw [Array.getElem?_eq_getElem hi] at ht
    have hv : p.tokens[s.tokens.size].val = .blockEnd := by rw [Option.some.inj ht]; exact hE e (by simp)
    have hr : raw[s.tokens.size].val = .blockEnd := by
      rcases hslots.2 s.tokens.size hi with he | ⟨hph,_⟩
      · rw [he,hv]
      · rw [hv] at hph; cases hph
    exact .inl (by rw [Array.getElem?_eq_getElem hir]; simp [hr])

open L4YAML.Tests.Guards.FlowPropertyTransport (keep)
open L4YAML.Tests.Guards.FlowFollowTransport (countBefore)

/-- A real raw token appears at its exact filtered cut. -/
lemma filter_kept_at {raw : Array PT} {i : Nat} {t : YamlToken}
    (h : raw[i]?.any (·.val = t) = true) (hn : t ≠ .placeholder) :
    L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (countBefore raw.toList keep i) = some t := by
  have hi : i < raw.size := by
    by_cases hlt : i < raw.size
    · exact hlt
    · rw [Array.getElem?_eq_none (by omega)] at h; cases h
  rw [Array.getElem?_eq_getElem hi] at h
  have hv : raw[i].val = t := by simpa using h
  have hk : keep raw[i] = true := by simp [keep,hv,hn]
  obtain ⟨hj,he⟩ := array_filter_getElem_correspondence raw keep i hi hk
  change countBefore raw.toList keep i < (raw.filter keep).size at hj
  change (raw.filter keep)[countBefore raw.toList keep i] = raw[i] at he
  unfold L4YAML.Proofs.TokenGrammar.tok
  rw [Array.getElem?_eq_getElem hj,he]
  simp [hv]

lemma filter_skip_placeholder {raw : Array PT} {i : Nat}
    (h : raw[i]?.any (·.val = .placeholder) = true) :
    countBefore raw.toList keep (i+1) = countBefore raw.toList keep i := by
  have hi : i < raw.size := by
    by_cases hlt : i < raw.size
    · exact hlt
    · rw [Array.getElem?_eq_none (by omega)] at h; cases h
  rw [Array.getElem?_eq_getElem hi] at h
  have hv : raw[i].val = .placeholder := by simpa using h
  have hfalse : keep raw[i] = false := by simp [keep,hv]
  unfold countBefore
  rw [List.take_add_one,List.getElem?_eq_getElem (by simpa using hi)]
  simp [hfalse]

/-- Parser-facing ordinary-sibling case: after removing reservations the
cut is exactly a key or closing block token on the actual scan. -/
theorem filtered_rearmed_body_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true)
    (hAmp : c ≠ '&') (hTag : c ≠ '!')
    (hline : s.line < p.line ∨ s.col = 0) :
    let f := L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (countBefore raw.toList keep s.tokens.size)
    f = some .blockEnd ∨ f = some .key := by
  rcases rearmed_body_follower path hraw hf hn hpre hstep hG hC ha hAmp hTag hline with h | ⟨hp,hk⟩
  · exact .inl (filter_kept_at h (by decide))
  · have he := filter_kept_at hk (by decide)
    rw [filter_skip_placeholder hp] at he
    exact .inr he

#print axioms filtered_rearmed_body_follower
#print axioms rearmed_body_follower
#print axioms completed_gap_is_pair
#print axioms rearmed_body_resolves_pair
end L4YAML.Tests.Guards.ActualSiblingPair
