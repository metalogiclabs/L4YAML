import GrammarFlowDirective
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.ScannerWhitespace
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek
open L4YAML.Tests.Guards.GrammarRoleCut
namespace L4YAML.Tests.Guards.GrammarRootFlow

lemma root_ws_accepts {s : ScannerState} (hf : s.inFlow = true)
    (hi : s.currentIndent < 0) : ∃ t, skipToContentWs s = .ok t := by
  unfold skipToContentWs
  split
  · have hff : (skipSpaces s).inFlow = true := by
      unfold ScannerState.inFlow at *
      rw [skipSpaces_preserves_flowLevel]; exact hf
    have hii : (skipSpaces s).currentIndent < 0 := by
      unfold ScannerState.currentIndent at *
      rw [skipSpaces_preserves_indents]; exact hi
    have hgate : ¬ ((skipSpaces s).col : Int) ≤ (skipSpaces s).currentIndent := by omega
    simp [hff,hgate]
  · exact ⟨_,rfl⟩

lemma root_flow_skip_loop (fuel : Nat) {s : ScannerState}
    (hf : s.inFlow = true) (hi : s.currentIndent < 0) :
    ∃ t, skipToContentLoop s fuel = .ok t := by
  induction fuel generalizing s with
  | zero => exact ⟨s,by simp [skipToContentLoop]⟩
  | succ f ih =>
    obtain ⟨w,hw⟩ := root_ws_accepts hf hi
    let q := skipToContentComment w
    have hfi : q.inFlow = true := by
      unfold q ScannerState.inFlow at *
      rw [skipToContentComment_preserves_flowLevel,skipToContentWs_preserves_flowLevel _ _ hw]
      exact hf
    have hci : q.currentIndent < 0 := by
      unfold q ScannerState.currentIndent at *
      rw [skipToContentComment_preserves_indents,skipToContentWs_preserves_indents _ _ hw]
      exact hi
    simp only [skipToContentLoop,hw]
    change (∃ t, (match q.peek? with
      | some c => if isLineBreakBool c then
          let z := consumeNewline q
          if !z.inFlow then skipToContentLoop {z with simpleKeyAllowed := true} f
          else skipToContentLoop z f
        else Except.ok q
      | none => Except.ok q) = Except.ok t)
    cases hpeek : q.peek?
    · exact ⟨q,rfl⟩
    · rename_i ch
      dsimp only
      split
      · have hfz : (consumeNewline q).inFlow = true := by
          unfold ScannerState.inFlow at *
          rw [L4YAML.Proofs.ScannerCorrectness.consumeNewline_preserves_flowLevel]; exact hfi
        have hiz : (consumeNewline q).currentIndent < 0 := by
          unfold ScannerState.currentIndent at *
          rw [consumeNewline_preserves_indents]; exact hci
        simpa [hfz] using ih hfz hiz
      · exact ⟨q,rfl⟩

theorem root_flow_preprocess (s : ScannerState)
    (hf : s.inFlow = true) (hi : s.currentIndent < 0) :
    ∃ out, scanNextToken_preprocess s = .ok out := by
  obtain ⟨w,hw⟩ := root_flow_skip_loop (s.inputEnd-s.offset+1) hf hi
  change skipToContent s = .ok w at hw
  have hfw : w.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [skipToContent_preserves_flowLevel _ _ hw]; exact hf
  unfold scanNextToken_preprocess
  simp [bind,Except.bind,pure,Except.pure,hw,hfw]
  repeat first | split | exact ⟨_,rfl⟩

lemma prep_flow_indent {s p : ScannerState} {c : Char}
    (hf : s.inFlow = true) (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    p.currentIndent = s.currentIndent := by
  have hf' : 0 < s.flowLevel := by unfold ScannerState.inFlow at hf; simp at hf; exact hf
  obtain ⟨w,hw,hp'⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hf' hp
  unfold ScannerState.currentIndent
  rw [hp',saveSimpleKey_preserves_indents,skipToContent_preserves_indents _ _ hw]

theorem accept_root_flow_punctuation {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : TapeCut i s) (hf : s.inFlow = true)
    (hi : s.currentIndent < 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hc : FlowChar c) :
    ∃ t, Recipe s (some t) ∧ TapeCut i t := by
  have hpi := prep_flow_indent hf hp
  exact L4YAML.Tests.Guards.GrammarFlowDirective.accept_inside_flow_cut path ht hf hp hc
    (by rw [hpi]; omega)

#print axioms root_flow_preprocess
#print axioms accept_root_flow_punctuation
end L4YAML.Tests.Guards.GrammarRootFlow
