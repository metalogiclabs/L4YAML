import NoFlowEndAtStep
import RefusalEndReceipt
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.ScanKeyUp
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeparatorCut
open L4YAML.Tests.Guards.RefusalEndReceipt
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.FlowEofLeaf

lemma prefix_keys {i : String} {s : ScannerState} (path : ScanPrefix i s) :
    FlowSync s ∧ KeyUp s := by
  induction path with
  | seed =>
    unfold scanSeed
    split
    · exact ⟨FlowSync.consumeBOM _ (FlowSync.emit _ _ (FlowSync_mk' i)),keyUp_seed_bom i⟩
    · exact ⟨FlowSync.emit _ _ (FlowSync_mk' i),keyUp_seed i⟩
  | step _ h ih =>
    exact ⟨FlowSync_scanNextToken _ _ ih.1 h,keyUp_step ih.1 ih.2 h⟩

open L4YAML.Tests.Guards.NoFlowEndAtStep in
lemma step_no_flow_eof {i : String} {s : ScannerState} {e : ScanError}
    (path : ScanPrefix i s) (h : scanNextToken s = .error e) : e.ctorIdx ≠ 33 := by
  have hp := (scanNextToken_ok (tc := true) s (prefix_keys path).2
      (fun _ _ _ _ _ => inferInstance)).ok e h
  cases e <;> first | exact hp.elim | exact Nat.ne_of_beq_eq_false rfl

open L4YAML.Tests.Guards.NoFlowEndAtStep in
lemma end_no_flow_eof {s : ScannerState} {e : ScanError} (h : EndError s e)
    (hf : s.flowLevel = 0) : e.ctorIdx ≠ 33 := by
  rcases h with ⟨h,_⟩ | ⟨_,_,rfl⟩ | ⟨_,_,h⟩ | ⟨_,_,_,h⟩
  · omega
  · exact Nat.ne_of_beq_eq_false rfl
  · have hp := (scanLoop_checkDanglingNode_ok (tc := true) s).ok e h
    cases e <;> first | exact hp.elim | exact Nat.ne_of_beq_eq_false rfl
  · have hp := (scanLoop_checkFlowValueIndent_ok (tc := true) s).ok e h
    cases e <;> first | exact hp.elim | exact Nat.ne_of_beq_eq_false rfl

/-- Only the grammar cut at a member's actual EOF is needed for this original leaf.
No global transport of the refuted Owed is assumed. -/
def MemberFlowEofCut : Prop := ∀ i s, Member i → ScanPrefix i s →
    scanNextToken s = .ok none → s.flowLevel ≠ 0 → CutCursor i s

lemma leaf33_from_eof_cut (H : MemberFlowEofCut) : ScansAt 33 := by
  intro i e h he hm
  obtain ⟨s,path,h⟩ := refusal_local h
  rcases h with h | ⟨h,hend⟩
  · exact step_no_flow_eof path h he
  · by_cases hf : s.flowLevel = 0
    · exact end_no_flow_eof hend hf he
    · exact hf (cut_at_eof_closed_flow path h (H i s hm path h hf))

#print axioms leaf33_from_eof_cut
end L4YAML.Tests.Guards.FlowEofLeaf
