import GrammarRoleFlowSeek
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek
open L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.FlowSync
namespace L4YAML.Tests.Guards.GrammarFlowCommon

lemma inside_landing_guards (s p : ScannerState) (h : s.inFlow = true) :
    LandingGuards s p := by
  constructor
  · simp [scanNextToken_checkDanglingNode,danglingNodePos?,h]
  · simp [scanNextToken_checkFlowValueIndent,underIndentedFlowValuePos?,h]

lemma inside_content_guards (p : ScannerState) (h : p.inFlow = true)
    (hd : p.directivesPresent = false) : ContentGuards p := by
  constructor
  · simp [scanNextToken_checkNoPendingDirectives,hd]
  · simp [scanNextToken_checkBareDocument,h]

lemma inside_structural_none {p : ScannerState} {c : Char}
    (hf : p.inFlow = true) (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent))
    (hmark : p.col = 0 → atDocumentStart p = false ∧ atDocumentEnd p = false)
    (hdir : c ≠ '%') : scanNextToken_dispatchStructural p c = .ok none := by
  unfold scanNextToken_dispatchStructural
  simp only [bind,Except.bind,pure,Except.pure,hf]
  by_cases hz : p.col = 0
  · obtain ⟨hs,he⟩ := hmark hz
    simp [hz,hs,he,hdir,hfloor]; omega
  · simp [hz,hdir,hfloor]

theorem accept_inside_flow_cut {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : TapeCut i s) (hflow : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hc : FlowChar c)
    (hd : p.directivesPresent = false)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent))
    (hclose : OuterCloseGuard (adOf p) c) :
    ∃ t, Recipe s (some t) ∧ TapeCut i t := by
  have hf : p.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [preprocess_preserves_flowLevel _ _ _ hp]
    exact hflow
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hzero : p.peekAt? 0 = p.peek? := rfl
  have hm : p.col = 0 → atDocumentStart p = false ∧ atDocumentEnd p = false := by
    intro hz
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp [atDocumentStart,atDocumentEnd,hzero,hpk]
  have hn : c ≠ '%' := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  exact accept_flow_cut path ht hp hc (inside_landing_guards _ _ hflow)
    (inside_structural_none hf hfloor hm hn) (inside_content_guards _ hf hd) hclose

#print axioms accept_inside_flow_cut
#print axioms inside_landing_guards
#print axioms inside_content_guards
#print axioms inside_structural_none
end L4YAML.Tests.Guards.GrammarFlowCommon
