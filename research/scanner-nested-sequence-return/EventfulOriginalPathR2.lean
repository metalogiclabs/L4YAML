import EventfulOriginalPathCycle
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace EventfulOriginalPathExecuted
open EventfulFlowExecuted
lemma strictPending (n b : Bool) : ∃ (slot : SurfPos) (level : Fin (stage n b (firstIndex n+7)).indents.size),
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b (firstIndex n+7)),
      ∀ mid,SBlockIndented (width (stage n b (firstIndex n+7)) level) .blockIn slot mid →
        ∀ ending,SCompactSeqTail (width (stage n b (firstIndex n+7)) level) mid ending → ExplValueLine (start n b) column ending := by
  obtain ⟨_,_,_,current⟩ := returnedOriginal n b
  exact current.pending_block_pack (bundleAt n b _ (by have := bounds n; omega))
lemma strictCompleted (n b : Bool) : ∃ (gram scan : SurfPos) (level : Fin (stage n b (firstIndex n+13)).indents.size),
    ScannerSurfCorr (stage n b (firstIndex n+13)) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b (firstIndex n+13)),
      ∀ mid,SSLComments gram mid → ∀ ending,SCompactSeqTail (width (stage n b (firstIndex n+13)) level) mid ending → ExplValueLine (start n b) column ending := by
  obtain ⟨_,_,_,current⟩ := secondMapping n b
  exact current.pending_content_pack_root
lemma strictValue (n b : Bool) : ∃ gram scan,ScannerSurfCorr (stage n b (firstIndex n+13)) scan ∧ GStar SSWhite gram scan ∧
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols (stage n b (firstIndex n+13)),∀ line,SSLComments gram line → ExplValueLine (start n b) column line := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := (family n b).atKey
  exact ⟨gram,scan,corr,whites,fun column member => (owners column member).surface.own_value_line⟩
end EventfulOriginalPathExecuted
