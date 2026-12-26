import GrammarFlowCommon
import L4YAML.Proofs.Scanner.DirectiveReplay
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerDirectivesPresent
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek
open L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarFlowCommon
namespace L4YAML.Tests.Guards.GrammarFlowDirective

/-- Pending directives are impossible at an actual reached flow state.
This composes the original token replay and its directive invariant. -/
lemma prefix_flow_no_directives {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (hf : s.inFlow = true) : s.directivesPresent = false := by
  cases hd : s.directivesPresent
  · rfl
  · have ha := (dirInv_of_prefix path).2.dpAD hd
    have hn := (L4YAML.Proofs.DirectiveReplay.inv_of_prefix path).arm ha
    simp [hf] at hn

theorem accept_inside_flow_cut {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : TapeCut i s) (hflow : s.inFlow = true)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hc : FlowChar c)
    (hfloor : ¬ (p.currentIndent ≥ 0 ∧ (p.col : Int) ≤ p.currentIndent)) :
    ∃ t, Recipe s (some t) ∧ TapeCut i t := by
  have hd := prefix_flow_no_directives path hflow
  have hdp : p.directivesPresent = false := by
    rw [preprocess_preserves_directivesPresent _ _ _ hp]
    exact hd
  exact GrammarFlowCommon.accept_inside_flow_cut path ht hflow hp hc hdp hfloor

#print axioms prefix_flow_no_directives
#print axioms accept_inside_flow_cut
end L4YAML.Tests.Guards.GrammarFlowDirective
