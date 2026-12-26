import GrammarTrackedQuestionAccept
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarTrackedCut
open L4YAML.Tests.Guards.GrammarTrackedSpanCut
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.RefusalEndReceipt
open L4YAML.Tests.Guards.RefusalFlowEnd
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTrackedEnd

lemma cut_eof_closed_flow {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (ht : TrackedCut i s) (hn : Recipe s none) : s.flowLevel = 0 := by
  obtain ⟨q,col,u,v,ps,live,ks,o,hq,hrole,hTape,hphase,hAlign,hreal,hfresh⟩ := ht
  have he := exhausted_of_scan_none path hn.run
  have hqe : Exhausted q := by unfold Exhausted at *; rw [hq]; exact he
  have hz : s.flowStack.toList.reverse = [] := by
    rcases next hTape with ⟨ha,_,_,_,_⟩ | ⟨r,k,x,y,rs,ls,hr,hn,_,_,_,_,_⟩
    · exact ha
    · exact (hn hqe).elim
  exact L4YAML.Tests.Guards.GrammarBracketReplay.agreesSize hz
    (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1

theorem finish_tracked_cut {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (ht : TrackedCut i s) (hn : Recipe s none)
    (hd : s.directivesPresent = false)
    (hD : scanLoop_checkDanglingNode s = .ok ())
    (hI : scanLoop_checkFlowValueIndent s = .ok ()) : EndRecipe s :=
  ⟨cut_eof_closed_flow path ht hn,hd,hD,hI⟩

open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarFlowDirective
open L4YAML.Tests.Guards.GrammarTrackedFlowAccept
open L4YAML.Tests.Guards.GrammarRootFlow

theorem accept_root_tracked_punctuation {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : TrackedCut i s) (hflow : s.inFlow = true)
    (hi : s.currentIndent < 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hc : FlowChar c) :
    ∃ t, Recipe s (some t) ∧ TrackedCut i t := by
  have hf : p.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
    exact hflow
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hzero : p.peekAt? 0 = p.peek? := rfl
  have hm : p.col = 0 → atDocumentStart p = false ∧ atDocumentEnd p = false := by
    intro hz
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [atDocumentStart,atDocumentEnd,hzero,hpk]
  have hn : c ≠ '%' := by rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have hpi := prep_flow_indent hflow hp
  have hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent) := by rw [hpi]; omega
  have hdp : p.directivesPresent = false := by
    rw [L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact prefix_flow_no_directives path hflow
  exact accept_tracked_flow_cut path ht hp hc (inside_landing_guards _ _ hflow)
    (inside_structural_none hf hfloor hm hn) (inside_content_guards _ hf hdp)

#print axioms accept_root_tracked_punctuation
#print axioms finish_tracked_cut
end L4YAML.Tests.Guards.GrammarTrackedEnd
