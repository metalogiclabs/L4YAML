import Tests.Guards.Proofs.TraceOrigin.PropertyRouteCarrier
import Tests.Guards.Proofs.TraceSidesCensus
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute L4YAML.Tests.Guards.PropertyRouteCarrier
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.TraceSidesCensus
namespace L4YAML.Tests.Guards.RepairedTraceCut

/-- The honest remaining indicator frontier. The original refutation-only side
is false. These are precisely the residue arms left after the new proved
stay/sequence reductions and the property-block-out producer are consumed. -/
def IndicatorFrontier (input : String) : Prop :=
  ∀ s t p c, BaseStep input s t → t.flowLevel = 0 →
    scanNextToken_preprocess s = .ok (some (p,c)) → BlockGate p c → IndicatorStep p t c →
    c = '-' ∨ c = '?' → ¬ NodeLast s →
    ((p.currentIndent < (p.col : Int) ∧ IndicatorOpenResidue ⟨input.toList,0⟩ s p c) ∨
      ((p.col : Int) ≤ p.currentIndent ∧ (¬ ∃ ks, StayTop p c ks) ∧ ¬ SeqAt s p c) ∨
      ((p.col : Int) ≤ p.currentIndent ∧ SeqAt s p c ∧ PropLast s ∧ ¬ PropertyOutPath input s)) →
    TFrames0 ⟨input.toList,0⟩ t

/-- Replacement for refutation-only SideIndicatorRest. It produces the actual
required TFrames0 when the dispatcher takes an owed arm. The old, impossible
proposition is not assumed anywhere. -/
lemma indicator_rest_produce {input : String} (F : IndicatorFrontier input)
    {s t p : ScannerState} {c : Char} (B : BaseStep input s t) (hz : t.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hg : BlockGate p c)
    (hi : IndicatorStep p t c) (hcr : c = '-' ∨ c = '?') (hn : ¬ NodeLast s)
    (ho : IndicatorOwed ⟨input.toList,0⟩ s p c) : TFrames0 ⟨input.toList,0⟩ t := by
  rcases ho with h | ⟨hle, hbad | hstay | ⟨hseq,hres⟩⟩
  · exact F _ _ _ _ B hz hp hg hi hcr hn (.inl h)
  · exact F _ _ _ _ B hz hp hg hi hcr hn (.inr (.inl ⟨hle,hbad.1,hbad.2⟩))
  · exact (left_indicator_no_stay B.2.2.1 B.2.1 hp hi (hcr.elim Or.inl (fun h => .inr (.inl h))) hle hstay.2).elim
  · by_cases path : PropertyOutPath input s
    · have hchar := hseq.1
      subst c
      exact propertyOutPath_closes_seqAt path B.2.1 B.1 hp hi hle hseq
    · have hchar := hseq.1
      subst c
      exact F _ _ _ _ B hz hp hg hi hcr hn (.inr (.inr ⟨hle,hseq,seqAtResidue_only_prop B hp hi hle hn hres,path⟩))

/-- The original frames gap with the false side replaced by actual production.
All closed sides are taken from their existing universal payers, and the
colon block uses the newly proved universal colon obligation. -/
lemma framesColonGap_repaired {input : String}
    (hcontent : SideContentRest input) (hind : IndicatorFrontier input)
    (hkey : SideKey input) (hahead : SideAheadRest input) (hclose : SideCloseKeyRest input) :
    FramesColonGap (ScanPrefix input) (KeyOpenPath input) input where
  block := fun sc s' h_ok h0 h0' hD hT hK path => by
    have B : BaseStep input sc s' := ⟨h_ok, h0, path, hD, hT, hK⟩
    refine ⟨fun hdir hmk hc hi hk => ?_, fun hkk ha => ?_, fun hk => ?_⟩
    rotate_left 2
    · by_cases hv : PropValueStep sc s'
      · exact (sideAheadValue input) sc s' B h0' hv
      · by_cases hq : PropSeqStep sc s'
        · exact (sideAheadSeq input) sc s' B h0' hq
        · exact hahead sc s' B h0' hv hq hk
    · obtain ⟨s_prep, c, hp, hd | hm | hf | hin | hcs⟩ := step_kind h_ok
      · obtain ⟨rfl, hcol, hg, hsd⟩ := hd
        exact absurd (hdir _ hp hcol hsd) ((sideDirective input) _ _ _ B h0' hp hcol hg hsd)
      · exact absurd hm (hmk _ _ hp)
      · have hfl : (adOf s_prep).flowLevel = 0 := by
          have := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
          unfold adOf; split <;> simp_all
        have := not_flow_of_block hf.2 hfl
        omega
      · obtain ⟨hg, hin⟩ := hin
        rcases hin.char with rfl | rfl | rfl
        · by_cases hn : NodeLast sc
          · exact (sideIndicatorNode input _ _ _ _ B h0' hp hg hin (.inl rfl) hn (hi _ _ hp hin (.inl rfl))).elim
          · exact indicator_rest_produce hind B h0' hp hg hin (.inl rfl) hn (hi _ _ hp hin (.inl rfl))
        · by_cases hn : NodeLast sc
          · exact (sideIndicatorNode input _ _ _ _ B h0' hp hg hin (.inr rfl) hn (hi _ _ hp hin (.inr rfl))).elim
          · exact indicator_rest_produce hind B h0' hp hg hin (.inr rfl) hn (hi _ _ hp hin (.inr rfl))
        · exfalso
          rcases (hk _ hp hin).split with x | x | x | x | x
          · exact sideColonKeySide input _ _ _ B h0' hp hg hin x
          · exact sideColonExplicit input _ _ _ B h0' hp hg hin x
          · exact sideColonLine input _ _ _ B h0' hp hg hin x
          · exact sideColonNoKey input _ _ _ B h0' hp hg hin x
          · exact L4YAML.Tests.Guards.TraceColonRest.not_colonOwedRest B hp hg hin x
      · obtain ⟨hg, hn, hcs⟩ := hcs
        exact absurd (hc _ _ hp hcs) ((Classical.em (NodeLast _)).elim
          ((sideContentNode input) _ _ _ _ B h0' hp hg hn hcs) (hcontent _ _ _ _ B h0' hp hg hn hcs))
    · by_cases hcs : ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧
          ContentStep s_prep s' c
      · obtain ⟨s_prep, c, hp, hcs⟩ := hcs
        obtain ⟨h1, h2, h3⟩ := hkk _ _ hp hcs
        exact hkey _ _ _ _ B h0' hp hcs ha h1 h2 h3
      · exact (sideKeyStay input) _ _ B h0' (fun s_prep c hp h => hcs ⟨s_prep, c, hp, h⟩) ha
  flowOpen := fun sc s' h_ok h0 h1 hD hT hK path => by
    have B : BaseStep input sc s' := ⟨h_ok, h0, path, hD, hT, hK⟩
    have hO : ¬ OpenOwed ⟨input.toList, 0⟩ sc s' := by
      by_cases hd : StayProp sc
      · exact (sideOpenProp input) _ _ B h1 hd
      by_cases hn : NodeLast sc
      · exact (sideOpenNode input) _ _ B h1 hn
      by_cases hp : PropLast sc
      · exact (sideOpenRest input) _ _ B h1 (fun h => h.elim hn hd) hp
      · exact (sideOpenReal input) _ _ B h1 (fun h => h.elim hn hd) hp
    refine ⟨fun h => absurd h hO, ?_, path.step h_ok,
      fun s_prep c hp hres => .opened path h_ok h0 h1 hp hres⟩
    rintro (h | h)
    · exact absurd h (open_no_residue (dirInv_of_prefix path).2 h_ok h0 h1)
    · exact absurd h hO
  flowStep := fun sc s' h_ok h1 h1' path => ⟨path.step h_ok, fun hk => hk.step h_ok h1 h1'⟩
  flowClose := fun sc s' h_ok h1 h0' hD path => by
    have C : CloseStep input sc s' := ⟨h_ok, h1, h0', path, hD⟩
    exact ⟨fun h => absurd h ((sideCloseLine input) _ _ C), 
      fun hk => (hk.split ValueLineOpen).elim ((sideCloseKeyValue input) _ _ C) fun hv =>
        (hv.split SeqLevelOpen).elim (fun h => (sideCloseKeySeq input) _ _ C (h.mono fun _ h => h.2))
          (hclose _ _ C),
      (sideCloseAhead input) _ _ C⟩

/-- The capstone's trace leaf now follows from these three honest residuals,
without asserting the refuted SideAll SideIndicatorRest. -/
lemma scanTraceGap_of_repaired_residual {input : String}
    (content : SideContentRest input) (indicator : IndicatorFrontier input)
    (demand : RemainingKeyDemand input) : ∃ B BF, ScanTraceGap B BF input := by
  obtain ⟨key,ahead,close⟩ := (remaining_key_demand_iff input).mp demand
  exact ⟨_,_,(framesColonGap_repaired content indicator key ahead close).framesKeyGap.framesFlowGap.framesGap.gap⟩

lemma traceAll_of_repaired_residual (hcontent : SideAll SideContentRest)
    (hind : SideAll IndicatorFrontier) (hkey : SideAll RemainingKeyDemand) : TraceAll :=
  fun input tokens hs hq => scanTraceGap_of_repaired_residual
    (hcontent input tokens hs hq) (hind input tokens hs hq) (hkey input tokens hs hq)

#print axioms indicator_rest_produce
#print axioms framesColonGap_repaired
#print axioms traceAll_of_repaired_residual
end L4YAML.Tests.Guards.RepairedTraceCut
