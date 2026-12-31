import GrammarOwnedSourceStep
import GrammarTrackedEnd
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarOwnedFlowAccept
open L4YAML.Tests.Guards.GrammarOwnedColonAccept
open L4YAML.Tests.Guards.GrammarOwnedQuestionAccept
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
namespace L4YAML.Tests.Guards.GrammarOwnedDispatch

/-- One native dispatch covers the five collection punctuation bytes and
both indicator bytes; it carries exact grammar ownership through every
transition. No caller supplies a scanner key-line equality. -/
def Indicator (s p : ScannerState) (c : Char) : Prop :=
  FlowChar c ∨ (c=':' ∧ ((p.peekAt? 1).all (fun x => isBlankBool x || isFlowIndicatorBool x)=true ∨ nativeRole s=.json)) ∨
  (c='?' ∧ (p.peekAt? 1).all isBlankBool=true)

theorem accept_flow_indicator {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : OwnedCut i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hi : Indicator s p c)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent)) :
    ∃ t, Recipe s (some t) ∧ NativeLiteralReceipt p t c ∧ OwnedCut i t := by
  rcases hi with hchar | ⟨rfl,hcolon⟩ | ⟨rfl,hquestion⟩
  · have hf' : p.inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
    have hz : p.peekAt? 0 = p.peek? := rfl
    have hm : p.col=0 → atDocumentStart p=false ∧ atDocumentEnd p=false := by
      intro _
      rcases hchar with rfl | rfl | rfl | rfl | rfl <;> simp [atDocumentStart,atDocumentEnd,hz,hpk]
    have hd : p.directivesPresent=false := by
      rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact prefix_flow_no_directives path hf
    have hne : c ≠ '%' := by rcases hchar with rfl | rfl | rfl | rfl | rfl <;> decide
    exact accept_owned_flow_cut path ht hp hchar (inside_landing_guards _ _ hf)
      (inside_structural_none hf' hfloor hm hne) (inside_content_guards _ hf' hd)
  · exact plan_owned_colon path ht hf hp hcolon hfloor
  · exact accept_owned_question path ht hf hp hquestion hfloor

theorem root_flow_indicator {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : OwnedCut i s) (hf : s.inFlow=true)
    (hroot : s.currentIndent<0) (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hi : Indicator s p c) :
    ∃ t, Recipe s (some t) ∧ NativeLiteralReceipt p t c ∧ OwnedCut i t := by
  apply accept_flow_indicator path ht hf hp hi
  have he := L4YAML.Tests.Guards.GrammarRootFlow.prep_flow_indent hf hp
  rw [he]; omega

/-- End of input cannot retain any open flow collection at an owned cut. -/
theorem eof_flow_closed {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (ht : OwnedCut i s) (hr : Recipe s none) : s.flowLevel=0 :=
  L4YAML.Tests.Guards.GrammarTrackedEnd.cut_eof_closed_flow path (L4YAML.Tests.Guards.GrammarOwnedCut.erase ht) hr

#print axioms accept_flow_indicator
#print axioms root_flow_indicator
#print axioms eof_flow_closed
end L4YAML.Tests.Guards.GrammarOwnedDispatch
