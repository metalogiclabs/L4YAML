import FlowValueObservations
import OriginalImplicitFlowValue
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace FlowValueOriginalExecuted
open FlowValueKeyExecuted
open RebuiltNestedFixture (ok_of_toOption)
lemma firstPark (n b v : Bool) : ∃ (slot : SurfPos) (root : Fin (stage n b v (firstIndex n+5)).indents.size),
    root.val=rootIndex n b v ∧ OriginalSequenceImplicitValue (start n b v) [] [] (stage n b v (firstIndex n+5)) root slot [.defineAnchor "a"] := by
  obtain ⟨root,slot,index,pending⟩ := initial n b v
  obtain ⟨returned,same,current⟩ := park n b v ⟨0,by decide⟩ pending (firstSurface n b v)
  exact ⟨slot,returned,same.trans index,current⟩
lemma valueSurface (n b v : Bool) : SDepth0 (start n b v) (stage n b v (firstIndex n+5)) := by
  obtain ⟨_,_,motion⟩ := firstSource n b v
  have closed:=(motion.close_path (flags n b v ⟨0,by decide⟩).2.2.2.2.2.2.2.2.1 (path n b v ⟨0,by decide⟩)).1
  exact closed.step (step n b v _ (by omega)) (zeros n b v).1 (zeros n b v).2.1 (bundleAt n b v _ (by omega))
lemma completeFirst (n b v : Bool) {slot : SurfPos} {root : Fin (stage n b v (firstIndex n+5)).indents.size}
    (current : OriginalSequenceImplicitValue (start n b v) [] [] (stage n b v (firstIndex n+5)) root slot [.defineAnchor "a"]) :
    ∃ returned : Fin (stage n b v (firstIndex n+5+valueLength v)).indents.size,returned.val=root.val ∧
      SDepth0 (start n b v) (stage n b v (firstIndex n+5+valueLength v)) ∧
      OriginalSequenceMapCompleted (start n b v) [] ([.defineAnchor "a"]++valueEvents v) (stage n b v (firstIndex n+5+valueLength v)) returned slot := by
  obtain ⟨character,_,raw,positive,proper,_,observed⟩ := valueFlags n b v
  have walking:=walk n b v (firstIndex n+5) (by omega)
  rw [character] at walking
  obtain ⟨delta,returned,same,coupled,surface,completed⟩ := current.actual_flow_value (valueSurface n b v)
    (bundleAt n b v _ (by omega)) (zeros n b v).2.1 walking (ok_of_toOption raw)
    (step n b v _ (by omega)) positive proper (valuePath n b v)
  have deltaEq : delta=valueEvents v := List.append_cancel_left (by
    simpa only [List.nil_append] using congrArg Prod.fst (coupled.symm.trans observed))
  subst delta
  exact ⟨returned,same,surface,completed⟩
end FlowValueOriginalExecuted
