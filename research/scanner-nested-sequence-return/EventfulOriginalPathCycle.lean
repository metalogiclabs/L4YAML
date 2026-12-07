import EventfulOriginalPathSeed
import EventfulOriginalCycle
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
lemma firstPark (n b : Bool) : ∃ (slot : SurfPos) (root : Fin (stage n b (firstIndex n+5)).indents.size),
    root.val=rootIndex n b ∧ OriginalSequenceImplicitValue (start n b) [] [] (stage n b (firstIndex n+5)) root slot [.defineAnchor "a"] := by
  obtain ⟨root,slot,index,pending⟩ := initial n b
  obtain ⟨returned,same,current⟩ := park n b ⟨0,by decide⟩ pending (firstSurface n b)
  exact ⟨slot,returned,same.trans index,current⟩
lemma firstMapping (n b : Bool) : ∃ (slot : SurfPos) (root : Fin (stage n b (firstIndex n+6)).indents.size),
    root.val=rootIndex n b ∧ OriginalSequenceMapCompleted (start n b) [] [.defineAnchor "a"] (stage n b (firstIndex n+6)) root slot := by
  obtain ⟨slot,root,index,current⟩ := firstPark n b
  obtain ⟨returned,same,completed⟩ := complete n b ⟨0,by decide⟩ current
  exact ⟨slot,returned,same.trans index,completed⟩
lemma returnedOriginal (n b : Bool) : ∃ (slot : SurfPos) (root : Fin (stage n b (firstIndex n+7)).indents.size),
    root.val=rootIndex n b ∧ OriginalSequencePending (start n b) [] [.defineAnchor "a"] (stage n b (firstIndex n+7)) root slot := by
  obtain ⟨slot,root,index,current⟩ := firstPark n b
  have upper:=bounds n
  obtain ⟨valueCharacter,valueBlock,valueProper,valueRaw⟩ := valueFlags n b ⟨0,by decide⟩
  have valueWalking:=walk n b (firstIndex n+5) (by omega)
  change (pair n b (firstIndex n+5)).2='b' at valueCharacter
  rw [valueCharacter] at valueWalking
  obtain ⟨dashCharacter,dashBlock,dashRaw,peek,nic,real,later,nonzero,below,row⟩ := returnFlags n b
  have dashWalking:=walk n b (firstIndex n+6) (by omega)
  rw [dashCharacter] at dashWalking
  have next : NextIsSep (stage n b (firstIndex n+6)) := by unfold NextIsSep; rw [peek]; decide
  let landing : Fin (stage n b (firstIndex n+6)).indents.size := ⟨rootIndex n b,by omega⟩
  have column : (stage n b (firstIndex n+6)).indents[landing].column=((prep n b (firstIndex n+6)).col:Int) := by
    change ((stage n b (firstIndex n+6)).indents[landing.val]?).map IndentEntry.column=_ at row
    rw [Array.getElem?_eq_getElem landing.isLt] at row
    exact Option.some.inj row
  obtain ⟨returned,same,pending⟩ := current.actual_value_return_with_key_events
    (bundleAt n b _ (by omega)) valueWalking valueBlock
    (by decide) (by decide) (by decide) (by decide) (by decide) (ok_of_toOption valueRaw) valueProper
    (step n b _ (by omega)) dashWalking dashBlock (ok_of_toOption dashRaw) next nic real later nonzero
    (by change root.val≤rootIndex n b; omega) below column
  exact ⟨slot,returned,same.trans index,pending⟩
lemma secondPark (n b : Bool) : ∃ (slot : SurfPos) (root : Fin (stage n b (firstIndex n+12)).indents.size),
    root.val=rootIndex n b ∧ OriginalSequenceImplicitValue (start n b) [] [.defineAnchor "a"]
      (stage n b (firstIndex n+12)) root slot [.defineAnchor "a"] := by
  obtain ⟨slot,root,index,pending⟩ := returnedOriginal n b
  obtain ⟨returned,same,current⟩ := park n b ⟨1,by decide⟩ pending (secondSurface n b)
  exact ⟨slot,returned,same.trans index,current⟩
/-- One witness exposes the SAME original slot at the real return and
second completed mapping, with both nonempty event prefixes preserved. -/
lemma sameSlotChain (n b : Bool) : ∃ (slot : SurfPos)
    (pendingRoot : Fin (stage n b (firstIndex n+7)).indents.size)
    (completedRoot : Fin (stage n b (firstIndex n+13)).indents.size),
    pendingRoot.val=rootIndex n b ∧ completedRoot.val=rootIndex n b ∧
    OriginalSequencePending (start n b) [] [.defineAnchor "a"] (stage n b (firstIndex n+7)) pendingRoot slot ∧
    OriginalSequenceMapCompleted (start n b) [] [.defineAnchor "a",.defineAnchor "a"]
      (stage n b (firstIndex n+13)) completedRoot slot := by
  obtain ⟨slot,root,index,pending⟩ := returnedOriginal n b
  obtain ⟨parkRoot,parkSame,current⟩ := park n b ⟨1,by decide⟩ pending (secondSurface n b)
  obtain ⟨completedRoot,completedSame,completed⟩ := complete n b ⟨1,by decide⟩ current
  exact ⟨slot,root,completedRoot,index,completedSame.trans (parkSame.trans index),pending,completed⟩
lemma secondMapping (n b : Bool) : ∃ (slot : SurfPos) (root : Fin (stage n b (firstIndex n+13)).indents.size),
    root.val=rootIndex n b ∧ OriginalSequenceMapCompleted (start n b) [] [.defineAnchor "a",.defineAnchor "a"]
      (stage n b (firstIndex n+13)) root slot := by
  obtain ⟨slot,_,root,_,index,_,completed⟩ := sameSlotChain n b
  exact ⟨slot,root,index,completed⟩
lemma family (n b : Bool) : CompletedOwnerFamily (start n b) [.defineAnchor "a",.defineAnchor "a"] (stage n b (firstIndex n+13)) := by
  obtain ⟨_,_,_,current⟩ := secondMapping n b
  exact current.owner_family
end EventfulOriginalPathExecuted
