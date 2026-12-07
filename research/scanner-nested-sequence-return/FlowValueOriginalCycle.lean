import FlowValueFirst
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
/-- A single original slot survives the eventful flow value AND real dash
return. The root identity and exact key/value prefix are exposed together. -/
lemma returnedOriginal (n b v : Bool) : ∃ (slot : SurfPos)
    (completedRoot : Fin (stage n b v (firstIndex n+5+valueLength v)).indents.size)
    (returned : Fin (stage n b v (firstIndex n+6+valueLength v)).indents.size),
    completedRoot.val=rootIndex n b v ∧ returned.val=rootIndex n b v ∧
    OriginalSequenceMapCompleted (start n b v) [] ([.defineAnchor "a"]++valueEvents v)
      (stage n b v (firstIndex n+5+valueLength v)) completedRoot slot ∧
    OriginalSequencePending (start n b v) [] ([.defineAnchor "a"]++valueEvents v)
      (stage n b v (firstIndex n+6+valueLength v)) returned slot ∧
    SDepth0 (start n b v) (stage n b v (firstIndex n+6+valueLength v)) := by
  obtain ⟨slot,root,index,parked⟩:=firstPark n b v
  obtain ⟨completedRoot,sameCompleted,surface,current⟩:=completeFirst n b v parked
  obtain ⟨character,block,raw,peek,nic,real,later,nonzero,below,row⟩:=returnFlags n b v
  have walking:=walk n b v (firstIndex n+5+valueLength v) (by omega)
  rw [character] at walking
  have next : NextIsSep (stage n b v (firstIndex n+5+valueLength v)) := by unfold NextIsSep;rw [peek];decide
  let landing : Fin (stage n b v (firstIndex n+5+valueLength v)).indents.size:=⟨rootIndex n b v,by omega⟩
  have column : (stage n b v (firstIndex n+5+valueLength v)).indents[landing].column=((prep n b v (firstIndex n+5+valueLength v)).col:Int) := by
    change ((stage n b v (firstIndex n+5+valueLength v)).indents[landing.val]?).map IndentEntry.column=_ at row
    rw [Array.getElem?_eq_getElem landing.isLt] at row
    exact Option.some.inj row
  have sizeStep : firstIndex n+5+valueLength v+1=firstIndex n+6+valueLength v := by omega
  rw [sizeStep] at raw
  obtain ⟨returned,same,pending⟩:=current.actual_dash (bundleAt n b v _ (by omega)) walking block (ok_of_toOption raw)
    next nic real later nonzero (by change completedRoot.val≤rootIndex n b v;omega) below column
  have afterSurface:=surface.step (by simpa only [sizeStep] using step n b v (firstIndex n+5+valueLength v) (by omega)) (zeros n b v).2.2.1 (by simpa only [sizeStep] using (zeros n b v).2.2.2)
    (bundleAt n b v _ (by omega))
  exact ⟨slot,completedRoot,returned,sameCompleted.trans index,same.trans (sameCompleted.trans index),current,pending,by simpa only [sizeStep] using afterSurface⟩
lemma secondMapping (n b v : Bool) : ∃ (slot : SurfPos)
    (returned : Fin (stage n b v (firstIndex n+6+valueLength v)).indents.size)
    (completed : Fin (stage n b v (firstIndex n+12+valueLength v)).indents.size),
    returned.val=rootIndex n b v ∧ completed.val=rootIndex n b v ∧
    OriginalSequencePending (start n b v) [] ([.defineAnchor "a"]++valueEvents v)
      (stage n b v (firstIndex n+6+valueLength v)) returned slot ∧
    OriginalSequenceMapCompleted (start n b v) [] (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"])
      (stage n b v (firstIndex n+12+valueLength v)) completed slot := by
  obtain ⟨slot,_,returned,_,index,_,pending,surface⟩:=returnedOriginal n b v
  have key2 : keyIndex n v ⟨1,by decide⟩=firstIndex n+6+valueLength v := by simp [keyIndex];omega
  have e2 : beforeEvents v ⟨1,by decide⟩=[.defineAnchor "a"]++valueEvents v := rfl
  have packaged : ∃ root : Fin (stage n b v (firstIndex n+6+valueLength v)).indents.size,
      root.val=rootIndex n b v ∧ OriginalSequencePending (start n b v) [] ([.defineAnchor "a"]++valueEvents v)
        (stage n b v (firstIndex n+6+valueLength v)) root slot := ⟨returned,index,pending⟩
  rw [← key2] at packaged
  obtain ⟨otherRoot,otherIndex,current2⟩:=packaged
  rw [← e2] at current2
  obtain ⟨parkRoot,parkSame,parked⟩:=park n b v ⟨1,by decide⟩ current2 (by simpa only [key2] using surface)
  have k5 : keyIndex n v ⟨1,by decide⟩+5=firstIndex n+11+valueLength v := by omega
  have k6 : keyIndex n v ⟨1,by decide⟩+6=firstIndex n+12+valueLength v := by omega
  have observations : let k:=keyIndex n v ⟨1,by decide⟩+5
      (pair n b v k).2='d' ∧ (prep n b v k).inFlow=false ∧
      (stage n b v k).currentIndent<((prep n b v k).col:Int) ∧
      (scanNextToken_dispatchContent (FlowKeyActive (prep n b v k)) 'd').toOption=some (stage n b v (k+1)) := by
    cases n <;> cases b <;> cases v <;> native_decide
  obtain ⟨character,block,proper,raw⟩:=observations
  have walking:=walk n b v (keyIndex n v ⟨1,by decide⟩+5) (by rw [k5];omega)
  rw [character] at walking
  obtain ⟨completed,same,done⟩:=parked.actual_leaf_with_key_events (bundleAt n b v _ (by rw [k5];omega)) walking block
    (by decide) (by decide) (by decide) (by decide) (by decide) (ok_of_toOption raw) proper
  have result : ∃ finalRoot : Fin (stage n b v (keyIndex n v ⟨1,by decide⟩+6)).indents.size,
      finalRoot.val=rootIndex n b v ∧ OriginalSequenceMapCompleted (start n b v) []
        (beforeEvents v ⟨1,by decide⟩++[.defineAnchor "a"])
        (stage n b v (keyIndex n v ⟨1,by decide⟩+6)) finalRoot slot :=
    ⟨completed,same.trans (parkSame.trans otherIndex),done⟩
  rw [k6,e2] at result
  obtain ⟨finalRoot,finalIndex,finalDone⟩:=result
  exact ⟨slot,returned,finalRoot,index,finalIndex,pending,finalDone⟩
lemma family (n b v : Bool) : CompletedOwnerFamily (start n b v)
    (([.defineAnchor "a"]++valueEvents v)++[.defineAnchor "a"])
    (stage n b v (firstIndex n+12+valueLength v)) := by
  obtain ⟨_,_,_,_,_,_,current⟩:=secondMapping n b v
  exact current.owner_family
end FlowValueOriginalExecuted
