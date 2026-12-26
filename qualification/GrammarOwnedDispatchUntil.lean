import GrammarDocumentEndCut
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
open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarOwnedUntil
open L4YAML.Tests.Guards.GrammarOwnedFlowUntil
open L4YAML.Tests.Guards.GrammarOwnedColonUntil
open L4YAML.Tests.Guards.GrammarOwnedQuestionUntil
open L4YAML.Tests.Guards.GrammarDocumentEndCut
namespace L4YAML.Tests.Guards.GrammarOwnedDispatchUntil
theorem accept_indicator_until {i : String} {s p : ScannerState} {c : Char} {e : SurfPos}
    (path : ScanPrefix i s) (ht : OwnedUntil i s e) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hi : Indicator s p c)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent)) :
    ∃ t, Recipe s (some t) ∧ NativeLiteralReceipt p t c ∧ OwnedUntil i t e := by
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
    exact accept_flow_until path ht (owned_until_not_exhausted path ht hf) hp hchar (inside_landing_guards _ _ hf)
      (inside_structural_none hf' hfloor hm hne) (inside_content_guards _ hf' hd)
  · exact plan_colon_until path ht hf hp hcolon hfloor
  · exact accept_question_until path ht hf hp hquestion hfloor

#print axioms accept_indicator_until
end L4YAML.Tests.Guards.GrammarOwnedDispatchUntil
