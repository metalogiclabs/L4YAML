import GrammarPartCut
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarPartCut
open L4YAML.Tests.Guards.GrammarOwnedUntil
namespace L4YAML.Tests.Guards.GrammarNativeSuccessAdvance

lemma successful_preprocess {s t : ScannerState} (hs : scanNextToken s=.ok (some t)) :
    ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) := by
  cases recipe_of_success hs with
  | structural hp _ _ | flow hp _ _ _ _ | indicator hp _ _ _ _ _ | content hp _ _ _ _ _ _ _ => exact ⟨_,_,hp⟩

/-- Native preprocessing can expose a naked hash, but no successful scanner
step consumes it as content. Thus every actual successful landing is the
separator-stripped source byte, not a synthetic cursor. -/
lemma no_success_hash {s p t : ScannerState} (hp : scanNextToken_preprocess s=.ok (some (p,'#')))
    (hs : scanNextToken s=.ok (some t)) : False := by
  have hpk := preprocess_peek_eq s p '#' hp
  have hz : p.peekAt? 0=p.peek? := rfl
  have hm : atDocumentStart p=false ∧ atDocumentEnd p=false := by simp [atDocumentStart,atDocumentEnd,hz,hpk]
  cases recipe_of_success hs with
  | structural hpre _ hstr =>
    rw [hp] at hpre; cases hpre
    simp [scanNextToken_dispatchStructural,hm.1,hm.2,pure,Except.pure] at hstr
    split at hstr <;> cases hstr
  | flow hpre _ _ _ hfl =>
    rw [hp] at hpre; cases hpre
    simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure] at hfl
    split at hfl <;> cases hfl
  | indicator hpre _ _ _ _ hbl =>
    rw [hp] at hpre; cases hpre
    simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure] at hbl
  | content hpre _ _ _ _ _ _ he =>
    rw [hp] at hpre; cases hpre
    simp [scanNextToken_dispatchContent,canStartPlainScalarBool,isIndicatorBool] at he

lemma prepared_offset_progress {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) : p.offset<t.offset := by
  have hpk := preprocess_peek_eq s p c hp
  have hmore := preprocess_hasMore s p c hp
  have hadoff : (adOf p).offset=p.offset := by unfold adOf; split <;> rfl
  have hadend : (adOf p).inputEnd=p.inputEnd := by unfold adOf; split <;> rfl
  have hadpk : (adOf p).peek?=some c := by rw [adOf_peek]; exact hpk
  have hadmore : (adOf p).offset<(adOf p).inputEnd := by rwa [hadoff,hadend]
  cases recipe_of_success hs with
  | structural hpre _ hstr =>
    rw [hp] at hpre; cases hpre
    exact dispatchStructural_offset_gt p t c hmore hstr
  | flow hpre _ _ _ hfl =>
    rw [hp] at hpre; cases hpre
    have h := dispatchFlowIndicators_offset_gt (adOf p) t c hadmore hfl
    rwa [hadoff] at h
  | indicator hpre _ _ _ _ hbl =>
    rw [hp] at hpre; cases hpre
    have h := dispatchBlockIndicators_offset_gt (adOf p) t c hadmore hbl
    rwa [hadoff] at h
  | content hpre _ hstr _ _ _ _ he =>
    rw [hp] at hpre; cases hpre
    have hnd := dispatchStructural_none_noDoc p c hstr
    have hnd' : ((adOf p).col == 0 && atDocumentBoundary (adOf p))=false := by unfold adOf; split <;> exact hnd
    have h := dispatchContent_offset_gt (adOf p) t c hadmore hadpk hnd' he
    rwa [hadoff] at h

lemma corr_strict_suffix {s t : ScannerState} {a b : SurfPos}
    (ha : ScannerSurfCorr s a) (hb : ScannerSurfCorr t b)
    (hin : t.input=s.input) (hoff : s.offset<t.offset) : b.chars <:+ a.chars ∧ b.chars.length<a.chars.length := by
  obtain ⟨mid,hm⟩ := corr_suffix_of_offset_le ha hb hin (Nat.le_of_lt hoff)
  refine ⟨⟨mid,hm.symm⟩,?_⟩
  have hn : mid≠[] := by
    intro he; subst mid; simp at hm
    obtain ⟨ps,hs,hso⟩ := ha.input_prefix
    obtain ⟨pt,ht,hto⟩ := hb.input_prefix
    have hp : ps=pt := by
      apply List.append_cancel_right (bs:=b.chars)
      rw [←hm,←hs,hm,←ht,hin]
    rw [hp,hto] at hso
    omega
  rw [hm,List.length_append]
  have hpos : 0<mid.length := List.length_pos_iff.mpr hn
  omega

/-- Every actual successful transition advances the logical separator cut
strictly, regardless of the source certificate for that transition. The
part-local preservation contract therefore does not need an advance oracle. -/
theorem native_success_advance {i : String} {s t : ScannerState}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t)) :
    (skipSep (surf i t)).chars <:+ (skipSep (surf i s)).chars ∧
    (skipSep (surf i t)).chars.length < (skipSep (surf i s)).chars.length := by
  obtain ⟨p,c,hp⟩ := successful_preprocess hs
  have hhash : c ≠ '#' := by intro h; subst c; exact no_success_hash hp hs
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  obtain ⟨a,ha,hskip⟩ := land_skip hsp hp
  have hland : skipSep (surf i s)=a := by rw [surf_of_corr (prefix_input path) hsp,hskip,prep_noncomment_stop hp ha hhash]
  obtain ⟨b,hb⟩ := corr_of_prefix (.step path hs)
  have hin : t.input=p.input := (prefix_input (.step path hs)).trans
    ((L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)).symm
  obtain ⟨hsub,hlt⟩ := corr_strict_suffix ha hb hin (prepared_offset_progress hp hs)
  have hb' := surf_of_corr (prefix_input (.step path hs)) hb
  rw [hland,hb']
  have hskip : (skipSep b).chars <:+ b.chars := skip_suffix false b.chars b.col
  exact ⟨hskip.trans hsub,Nat.lt_of_le_of_lt hskip.length_le hlt⟩

/-- The done branch of a part cut cannot step successfully. -/
lemma exhausted_no_success {i : String} {s t : ScannerState} (path : ScanPrefix i s)
    (he : (skipSep (surf i s)).chars=[]) (hs : scanNextToken s=.ok (some t)) : False := by
  have ⟨_,hlt⟩ := native_success_advance path hs
  rw [he] at hlt
  simp at hlt

/-- The only remaining proof for the actual original ScansAt 33 is successful
part-local preservation (no separate progress or document transition oracle). -/
def PartPreservation : Prop := ∀ i s t b e z, Member i → ScanPrefix i s → ActivePart i s b e z →
  scanNextToken s=.ok (some t) → OwnedUntil i t e

theorem part_cut_prefix (H : PartPreservation) {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) : PartCut i s := by
  induction path with
  | seed => exact part_cut_seed hm
  | step hpath hs ih =>
    rcases ih with ⟨_,he⟩ | ⟨b,e,z,ha⟩
    · exact (exhausted_no_success hpath he hs).elim
    · obtain ⟨hsub,hlt⟩ := native_success_advance hpath hs
      exact recenter (.step hpath hs) ha (H i _ _ b e z hm hpath ha hs) hsub hlt

theorem leaf33_from_part_preservation (H : PartPreservation) : L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 := by
  intro i e hs he hm
  obtain ⟨s,path,h⟩ := refusal_local hs
  rcases h with h | ⟨h,hend⟩
  · exact L4YAML.Tests.Guards.FlowEofLeaf.step_no_flow_eof path h he
  · exact L4YAML.Tests.Guards.FlowEofLeaf.end_no_flow_eof hend (eof_closed path (part_cut_prefix H hm path) h) he

#print axioms native_success_advance
#print axioms part_cut_prefix
#print axioms leaf33_from_part_preservation
end L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
