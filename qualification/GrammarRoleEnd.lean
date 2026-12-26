import GrammarFlowGlued
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.RefusalEndReceipt
open L4YAML.Tests.Guards.RefusalFlowEnd
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarRoleEnd
lemma cut_eof_closed_flow {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s) (hn : Recipe s none) :
    s.flowLevel = 0 := by
  obtain ⟨q,col,u,v,hq,hrole,hTape,hreal⟩ := ht
  have he := exhausted_of_scan_none path hn.run
  have hqe : Exhausted q := by unfold Exhausted at *; rw [hq]; exact he
  have hz : s.flowStack.toList.reverse = [] := by
    rcases tape_next hTape with ⟨ha,_,_⟩ | ⟨r,k,x,y,_,hn,_,_⟩
    · exact ha
    · exact (hn hqe).elim
  exact L4YAML.Tests.Guards.GrammarBracketReplay.agreesSize hz
    (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1

theorem finish_role_cut {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s) (hn : Recipe s none)
    (hd : s.directivesPresent = false)
    (hD : scanLoop_checkDanglingNode s = .ok ())
    (hI : scanLoop_checkFlowValueIndent s = .ok ()) : EndRecipe s :=
  ⟨cut_eof_closed_flow path ht hn,hd,hD,hI⟩

#print axioms cut_eof_closed_flow
#print axioms finish_role_cut
end L4YAML.Tests.Guards.GrammarRoleEnd
