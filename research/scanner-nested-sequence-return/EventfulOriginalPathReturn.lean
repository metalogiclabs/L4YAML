import EventfulOriginalPathCycle
import EventfulOriginalAncestorReturn
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000
namespace EventfulOriginalPathReturn
open EventfulFlowExecuted
lemma first (n b : Bool) : CompletedValueTraceOrigins (start n b) [.defineAnchor "a",.defineAnchor "a"] (stage n b (firstIndex n+15)) :=
  EventfulOriginalAncestorReturn.turn n b ⟨0,by cases n <;> decide⟩ (EventfulOriginalPathExecuted.family n b)
lemma returnedFamily (n b : Bool) : CompletedOwnerFamily (start n b) [.defineAnchor "a",.defineAnchor "a"] (stage n b (firstIndex n+15)) :=
  (first n b).owner_family
lemma second (b : Bool) : CompletedValueTraceOrigins (start true b) [.defineAnchor "a",.defineAnchor "a"] (stage true b 20) :=
  EventfulOriginalAncestorReturn.turn true b ⟨1,by decide⟩ (returnedFamily true b)
lemma finalFamily (b : Bool) : CompletedOwnerFamily (start true b) [.defineAnchor "a",.defineAnchor "a"] (stage true b 20) :=
  (second b).owner_family
lemma connected (b : Bool) :
    CompletedOwnerFamily (start true b) [.defineAnchor "a",.defineAnchor "a"] (stage true b 16) ∧
    CompletedOwnerFamily (start true b) [.defineAnchor "a",.defineAnchor "a"] (stage true b 18) ∧
    CompletedOwnerFamily (start true b) [.defineAnchor "a",.defineAnchor "a"] (stage true b 20) ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b 16)=[0,2] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b 18)=[0] ∧
    L4YAML.Proofs.RegisterWitness.markedCols (stage true b 20)=[] :=
  ⟨EventfulOriginalPathExecuted.family true b,returnedFamily true b,finalFamily b,
    EventfulOriginalAncestorReturn.initialMarks true b,EventfulOriginalAncestorReturn.marks true b,
    EventfulOriginalAncestorReturn.finalMarks b⟩
end EventfulOriginalPathReturn
