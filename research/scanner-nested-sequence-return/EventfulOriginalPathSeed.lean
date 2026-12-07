import OriginalFlowValueFromPath
import EventfulOriginalSeed
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace EventfulOriginalPathExecuted
open EventfulFlowExecuted EventfulOriginalExecuted
open RebuiltNestedFixture (ok_of_toOption)
lemma syncAt (n b : Bool) (k : Nat) (bound : k≤16) :
    L4YAML.Proofs.FlowSync.FlowSync (stage n b k) := by
  induction k with
  | zero => exact scanSeed_flowSync (input n b)
  | succ k ih => exact L4YAML.Proofs.FlowSync.FlowSync_scanNextToken _ _ (ih (by omega)) (step n b k (by omega))
lemma park (n b : Bool) (j : Fin 2) {root : Fin (stage n b (keyIndex n j)).indents.size} {slot : SurfPos}
    (current : OriginalSequencePending (start n b) [] (beforeEvents j) (stage n b (keyIndex n j)) root slot)
    (surface : SDepth0 (start n b) (stage n b (keyIndex n j))) :
    ∃ returned : Fin (stage n b (keyIndex n j+5)).indents.size,returned.val=root.val ∧
      OriginalSequenceImplicitValue (start n b) [] (beforeEvents j) (stage n b (keyIndex n j+5)) returned slot [.defineAnchor "a"] := by
  have upper:=bounds n
  have jBound:=j.isLt
  obtain ⟨character,zero,_,_,raw,_,_,_,positive,fresh,_,_,_,_,colonChar,colonRaw,block,live,nonempty,observed⟩ := flags n b j
  obtain ⟨noDirectives,proper⟩ := parkFlags n b j
  have openingWalk:=walk n b (keyIndex n j) (by unfold keyIndex; omega)
  rw [character] at openingWalk
  have colonWalk:=walk n b (keyIndex n j+4) (by unfold keyIndex; omega)
  rw [colonChar] at colonWalk
  have active : FlowKeyActive (prep n b (keyIndex n j))=prep n b (keyIndex n j) := by
    unfold FlowKeyActive
    rw [noDirectives]
    rfl
  have openingRaw : scanNextToken_dispatchFlowIndicators (FlowKeyActive (prep n b (keyIndex n j))) '['=.ok (some (stage n b (keyIndex n j+1))) := by
    rw [active]
    exact ok_of_toOption raw
  obtain ⟨keyEvents,returned,same,coupled,produced⟩ := current.actual_flow_value_from_path surface
    (bundleAt n b _ (by unfold keyIndex; omega)) zero openingWalk openingRaw
    (step n b _ (by unfold keyIndex; omega)) positive proper fresh (syncAt n b _ (by unfold keyIndex; omega))
    (path n b j) colonWalk block (ok_of_toOption colonRaw)
    (step n b _ (by unfold keyIndex; omega)) live nonempty
  have eventEq : beforeEvents j++keyEvents=beforeEvents j++[.defineAnchor "a"] := by
    simpa only [List.nil_append] using congrArg Prod.fst (coupled.symm.trans observed)
  have delta : keyEvents=[.defineAnchor "a"] := List.append_cancel_left eventEq
  subst keyEvents
  exact ⟨returned,same,produced⟩
end EventfulOriginalPathExecuted
