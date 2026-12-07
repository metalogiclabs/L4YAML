import FlowValueOriginalCycle
import FlowValueEventLaws
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace FlowValueOriginalExecuted
open FlowValueKeyExecuted
lemma strictPending (n b v : Bool) : ∃ (slot : SurfPos) (level : Fin (stage n b v (firstIndex n+6+valueLength v)).indents.size),
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b v (firstIndex n+6+valueLength v)),
      ∀ mid,SBlockIndented (width (stage n b v (firstIndex n+6+valueLength v)) level) .blockIn slot mid →
        ∀ ending,SCompactSeqTail (width (stage n b v (firstIndex n+6+valueLength v)) level) mid ending → ExplValueLine (start n b v) column ending := by
  obtain ⟨_,_,_,_,_,_,current,_⟩ := returnedOriginal n b v
  exact current.pending_block_pack (bundleAt n b v _ (by have := bounds n; omega))
lemma strictCompleted (n b v : Bool) : ∃ (gram scan : SurfPos) (level : Fin (stage n b v (firstIndex n+12+valueLength v)).indents.size),
    ScannerSurfCorr (stage n b v (firstIndex n+12+valueLength v)) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b v (firstIndex n+12+valueLength v)),
      ∀ mid,SSLComments gram mid → ∀ ending,SCompactSeqTail (width (stage n b v (firstIndex n+12+valueLength v)) level) mid ending → ExplValueLine (start n b v) column ending := by
  obtain ⟨_,_,_,_,_,_,current⟩ := secondMapping n b v
  exact current.pending_content_pack_root
lemma strictValue (n b v : Bool) : ∃ gram scan,ScannerSurfCorr (stage n b v (firstIndex n+12+valueLength v)) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b v (firstIndex n+12+valueLength v)),∀ line,SSLComments gram line → ExplValueLine (start n b v) column line := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := (family n b v).atKey
  exact ⟨gram,scan,corr,whites,fun column member => (owners column member).surface.own_value_line⟩
lemma valueDeltaNonempty (v : Bool) : valueEvents v≠[] := by cases v <;> decide
lemma cannotEraseActualValue (n b v : Bool) : ∃ (slot : SurfPos) (root : Fin (stage n b v (firstIndex n+5+valueLength v)).indents.size),
    OriginalSequenceMapCompleted (start n b v) [] ([.defineAnchor "a"]++valueEvents v)
      (stage n b v (firstIndex n+5+valueLength v)) root slot ∧
    ¬ OriginalSequenceMapCompleted (start n b v) [] [.defineAnchor "a"]
      (stage n b v (firstIndex n+5+valueLength v)) root slot := by
  obtain ⟨slot,root,_,parked⟩:=firstPark n b v
  obtain ⟨returned,_,_,current⟩:=completeFirst n b v parked
  exact ⟨slot,returned,current,current.cannot_erase_value_events (valueDeltaNonempty v)⟩
end FlowValueOriginalExecuted
