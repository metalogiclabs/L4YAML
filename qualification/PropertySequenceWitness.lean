import IndicatorCounterexample
import TraceIndicatorRoute
import PropertySeqAtRoute
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge L4YAML.Proofs.Serialization.TraceOf.ContentBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.IndicatorCounterexample
open L4YAML.Tests.Guards.PropertySeqAtRoute
open L4YAML.Tests.Guards.TraceIndicatorRoute
namespace L4YAML.Tests.Guards.PropertySequenceWitness
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def blockEntryLastB (s : ScannerState) : Bool := match s.tokens.back? with | some t => t.val == .blockEntry | none => false
lemma not_blockEntry_1 : ¬ ∃ t, s1.tokens.back? = some t ∧ t.val = .blockEntry := by
  have h : blockEntryLastB s1 = false := by native_decide
  rintro ⟨t,ht,hv⟩
  simp [blockEntryLastB,ht,hv] at h

/-- On the actual prefix of the counterexample, the old frames proof supplies
its block-out continuation at the colon park. This is the producer evidence
that must survive the tag step. -/
lemma outPark1 : ∃ sp_block sp_scan n ev_c ev,
    TSLYamlStream ⟨input.toList,0⟩ s1 sp_block ev_c ev [] ∧ ScannerSurfCorr s1 sp_scan ∧
    (∀ sp_mid ev_n, TBlockNode (n+1) .blockOut sp_scan sp_mid ev_n →
      TResumeFrames (TDocStream ⟨input.toList,0⟩ s1) (pendLevels s1) sp_mid (ev_c ++ ev ++ ev_n)) ∧
    IndentFloor s1 (n+1) ∧ IndentCeil s1 (n+1) ∧ NextIsSep s1 := by
  obtain ⟨b,sp_block,sp_scan,ev_c,ev,p,hS,hP,hcorr,_,_,_,_,_⟩ := frames1
  have htop : ¬ s1.currentIndent < 0 := by native_decide
  cases hP with
  | noPending _ _ _ _ _ _ _ ht => exact (htop ht).elim
  | pendingDocEnd _ _ _ _ _ _ _ _ ht => exact (htop ht).elim
  | pendingDirective _ _ _ _ _ _ ht => exact (htop ht).elim
  | pendingDocStart _ _ _ _ _ _ _ _ _ ht => exact (htop ht).elim
  | pendingContent _ _ _ _ _ _ _ _ _ _ hl => exact (not_finished1 hl).elim
  | pendingProps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl => exact (not_prop1 hl).elim
  | pendingBlock _ _ _ _ _ _ _ _ _ _ _ _ hd => exact (not_blockEntry_1 (by obtain ⟨t,ht,hv,_⟩ := hd; exact ⟨t,ht,hv⟩)).elim
  | pendingMapValue _ _ n _ _ h_close h_floor h_next _ _ _ _ h_ceil =>
    exact ⟨_,_,n,_,_,hS,hcorr,h_close,h_floor,h_ceil,h_next⟩
  | pendingKey _ _ n _ _ h_close h_floor h_next _ _ _ _ h_ceil =>
    exact ⟨_,_,n,_,_,hS,hcorr,fun _ _ h => h_close _ _ (.node _ _ _ _ _ h),h_floor,h_ceil,h_next⟩
  | pendingBlockContent _ _ _ _ _ _ _ _ _ _ _ _ hl => exact (not_node1 hl).elim

/-- The property acquisition preserves the original block-out route, then the
new producer pays the formerly impossible indicator at its real mapping column. -/
lemma frames3_new : TFrames0 ⟨input.toList,0⟩ s3 := by
  obtain ⟨sp_block,sp_scan,n,ev_c,ev,hS,hcorr,h_close,h_floor,h_ceil,h_next⟩ := outPark1
  obtain ⟨sp_prep,hcorr_prep,hr⟩ := preprocess_some_separate_at_floor (n+1) s1 sp_scan p1 '!' h_floor hcorr hp1
    (GStar.nil _) (fun _ _ => h_next.gate)
  have h_sepfl : SSeparate (n+1) .flowOut sp_scan sp_prep ∧ n+1 ≤ minContentIndentOf p1 := by
    rcases hr with ⟨hsep | ⟨he,_,_⟩,hfl⟩ | ⟨sp_mid,hssl,hcol,hu,_,_,_⟩
    · exact ⟨hsep,hfl⟩
    · exfalso
      have hc1 : s1.col = 1 := by native_decide
      have hc2 : p1.col = 2 := by native_decide
      rw [← hcorr.col_eq] at hc1
      rw [← hcorr_prep.col_eq,he] at hc2
      omega
    · exfalso
      have h := underRun_col h_floor hcorr hcorr_prep hssl hcol hu hp1 (by decide) (.inl (by native_decide))
      have h1 : p1.col = 2 := by native_decide
      have h2 : minContentIndentOf s1 = 1 := by native_decide
      omega
  have had : adOf p1 = p1 := by
    unfold adOf
    rw [if_neg (by native_decide : p1.allowDirectives ≠ true)]
  have hdisp : scanNextToken_dispatchContent p1 '!' = .ok s2 := by
    have h := hc1.2.2
    change scanNextToken_dispatchContent (adOf p1) '!' = .ok s2 at h
    rwa [had] at h
  have hpeek := preprocess_some_peek hp1
  have hnb : p1.col = 0 → atDocumentBoundary p1 = false := fun h => ((by native_decide : p1.col ≠ 0) h).elim
  have hpf0 : p1.flowLevel = 0 := by native_decide
  obtain ⟨sp_a,arm⟩ := contentArm_of_dispatch p1 sp_prep '!' hcorr_prep hpeek hnb (fun h => by omega) hdisp
  have hcorr_a := ContentArm_corr arm
  obtain ⟨ev_p,hpush,hdisj⟩ := accum_step_content_trace_out arm hcorr_prep hpeek hpf0 hdisp
  rcases hdisj with ⟨_,_,_,_,_,hv⟩ | ⟨_,hn,_⟩ | ⟨_,hn,_⟩ | ⟨hn,_,_⟩ | ⟨_,htag,hnext2⟩ | ⟨hn,_⟩
  · exact (hv.2.1 rfl).elim
  · rcases hn with hn | hn <;> cases hn
  · rcases hn with hn | hn <;> cases hn
  · cases hn
  · have hS2 : TSLYamlStream ⟨input.toList,0⟩ s2 sp_block ev_c (ev ++ ev_p) [] := by
      refine ⟨hS.stream,?_⟩
      rw [hpush.goOut_at [],preprocess_goOut hp1,hS.events]
      simp
    have hprops : TCNsProperties (n+1) .flowOut sp_prep sp_a ev_p := by
      simpa using TCNsProperties.tagFirst sp_prep sp_a sp_a ev_p [] htag (TOpt.none _)
    have hn : n+1 = 1 := (h_ceil.eq h_floor.2).trans (by native_decide)
    have hfloor2 : IndentFloor s2 (n+1) := by
      rw [hn]
      exact ⟨by native_decide,by native_decide⟩
    have hout2 : ∀ sp_mid ev_n, TBlockNode (n+1) .blockOut sp_scan sp_mid ev_n →
        TResumeFrames (TDocStream ⟨input.toList,0⟩ s2) (pendLevels s2) sp_mid (ev_c++ev++ev_n) := by
      intro sp_mid ev_n hn
      have hlevels : pendLevels s2 = pendLevels s1 := by native_decide
      rw [hlevels]
      exact (h_close _ _ hn).imp (fun e ev' h hd => h (docFree_back hcorr h12 hp1 hnb e hd))
    have b2 := bundle_of_prefix path2
    have hnew := seqAtOpen_of_props hS2 hcorr_a s2f b2.base b2.mono hp2 hi2 (by native_decide)
      (by native_decide) (ks := []) (by native_decide) h_sepfl.1 hprops hout2 hfloor2 hnext2
    have ht := hnew.resolve_right (fun ⟨_,hcor,hws,hnz⟩ =>
      left_indicator_no_stay path2 s2f hp2 hi2 (.inl rfl) (by native_decide) ⟨_,_,hcorr_a,hcor,hws,hnz⟩)
    exact ht.back_step frames2 h23 hp2 (hi2.not_boundary hp2)
  · cases hn

lemma finalStop : scanNextToken s3 = .ok none := okN_eq (by native_decide)
lemma finalDP : s3.directivesPresent = false := by native_decide
lemma finalDng : scanLoop_checkDanglingNode s3 = .ok () := okU_eq (by native_decide)
lemma finalFV : scanLoop_checkFlowValueIndent s3 = .ok () := okU_eq (by native_decide)
lemma actual_tokens : scan input = .ok ((unwindIndents s3 (-1)).emit .streamEnd).tokens := by
  change scanLoop s0 ((input.utf8ByteSize+1)*4) = _
  have h : (input.utf8ByteSize+1)*4 = 24 := by native_decide
  rw [h]
  simp only [scanLoop,h01,h12,h23,finalStop,s3f,finalDP,finalDng,finalFV]
  rfl

/-- The same accepted counterexample now has its ACTUAL scanner event trace
in the annotated grammar, using the new property-sequence producer. -/
lemma trace_repaired (tokens : Array (Positioned YamlToken)) (hs : scan input = .ok tokens) :
    TraceOf input (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents tokens) := by
  rw [actual_tokens] at hs
  cases hs
  exact finish_of_frames0 frames3_new finalStop finalDP finalDng finalFV

#print axioms trace_repaired
#print axioms frames3_new
end L4YAML.Tests.Guards.PropertySequenceWitness
