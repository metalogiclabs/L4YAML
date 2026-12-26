import StreamCensus
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.StreamGuardSource L4YAML.Tests.Guards.StreamFusion
namespace L4YAML.Tests.Guards.StreamLanding

/-- Only a completed flow node can still matter, at precisely these two observation points. -/
def Observe (s : ScannerState) : Prop :=
  (∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧
      scanNextToken_checkDanglingNode s p=.ok () ∧ p.simpleKeyAllowed=true) ∨
  (scanNextToken s=.ok none ∧ s.directivesPresent=false ∧ scanLoop_checkDanglingNode s=.ok ())

def ClosedValue : Prop :=
  ∀ i s, Member i → Joint i s → s.flowLevel=0 → Observe s → underIndentedFlowValuePos? s=none

theorem exact22 : ScansAt 22 ↔ ClosedValue := by
  constructor
  · intro h i s hm j hz ho
    cases hv : underIndentedFlowValuePos? s with
    | none => rfl
    | some v =>
      exfalso
      apply h i (.underIndentedFlowContent v.line v.col) _ rfl hm
      apply site_implies_refusal
      refine ⟨s,j.reached,?_⟩
      rcases ho with ⟨p,c,hp,hd,ha⟩|⟨hn,hd,hg⟩
      · left
        simp only [scanNextToken,hp,bind,Except.bind,hd,scanNextToken_checkFlowValueIndent,ha,hv,ite_true]
      · exact .inr ⟨hn,.inr (.inr (.inr ⟨hz,hd,hg,by simp [scanLoop_checkFlowValueIndent,hv]⟩))⟩
  · intro h i e hr he hm
    obtain ⟨s,path,hx⟩ := refusal_local hr
    have j := joint hm path
    rcases hx with hx|⟨hn,hx⟩
    · obtain ⟨p,c,hp,hd,ha,hv⟩ := (step_split hm path hx).2 he
      by_cases hz : s.flowLevel=0
      · rw [h i s hm j hz (.inl ⟨p,c,hp,hd,ha⟩)] at hv; cases hv
      · have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
        simp [underIndentedFlowValuePos?,hf] at hv
    · rcases hx with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,hd⟩|⟨hz,hd,hg,hv⟩
      · cases he
      · cases he
      · unfold scanLoop_checkDanglingNode at hd; split at hd <;> cases hd; cases he
      · simp [scanLoop_checkFlowValueIndent,h i s hm j hz (.inr ⟨hn,hd,hg⟩)] at hv

#print axioms exact22
end L4YAML.Tests.Guards.StreamLanding
