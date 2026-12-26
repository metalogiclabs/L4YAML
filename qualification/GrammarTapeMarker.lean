import GrammarTapeNext
import L4YAML.Proofs.Scanner.StepFacts
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarReceiptTape
open L4YAML.Tests.Guards.GrammarTapeEof
open L4YAML.Tests.Guards.GrammarTapeNext
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeMarker

lemma start_marker_outside_flow {s p s' : ScannerState} {c : Char} (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : atDocumentStart p = true) : p.flowLevel = 0 := by
  by_cases hf : p.flowLevel = 0
  · exact hf
  exfalso
  have hin : p.inFlow = true := by simp [ScannerState.inFlow]; omega
  have hcol : (p.col == 0) = true := by
    simp only [atDocumentStart, Bool.and_eq_true] at hat; exact hat.1.1.1.1
  have hs : ∀ r, scanNextToken_dispatchStructural p c ≠ .ok r := by
    intro r hr
    unfold scanNextToken_dispatchStructural at hr
    simp only [hin, hcol, hat, Bool.true_and, Bool.true_or, ↓reduceIte] at hr
    repeat' split at hr
    all_goals cases hr
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure, hpre] at h
  repeat' split at h
  all_goals first | cases h; done | exact hs _ (by assumption)

lemma zero_stack {i : String} {s : ScannerState} (path : ScanPrefix i s) (h : s.flowLevel = 0) :
    s.flowStack.toList.reverse = [] := by
  have hn := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1.1
  have hz : s.flowStack.size = 0 := hn.symm.trans h
  have he : s.flowStack = #[] := Array.size_eq_zero_iff.mp hz
  simp [he]

/-- A marker is a synchronizing cut. The original grammar member supplies
the rest of the grammar independently of all earlier tape transport. -/
theorem marker_tape {i : String} {s p t : ScannerState} {c : Char}
    (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) (h : scanNextToken s = .ok (some t))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c))) (hm : MarkerStep p t) : TapeCut i t := by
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
      have ht := join (explicitBody hb) (chain_tape hc)
      refine ⟨⟨rest,3⟩,f.col,?_,?_⟩
      · rw [surf_of_corr (prefix_input (.step path h)) hcr]
      · rw [zero_stack (.step path h) hz]
        obtain ⟨cs,k⟩ := f
        simp only at hf
        subst cs
        exact ht []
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
      have ht := join (one (.comments hb)) (chain_tape hc)
      refine ⟨⟨rest,3⟩,f.col,?_,?_⟩
      · rw [surf_of_corr (prefix_input (.step path h)) hcr]
      · rw [zero_stack (.step path h) hz]
        obtain ⟨cs,k⟩ := f
        simp only at hf
        subst cs
        exact ht []

#print axioms marker_tape
end L4YAML.Tests.Guards.GrammarTapeMarker
