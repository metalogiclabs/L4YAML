import OriginalImplicitColon
import OriginalSequenceMapReturn
import ActualProperBlockLeaf
import OriginalSequenceFlowOpening
import ActualFlowCloseBack
import ActualFlowKeyMetadata
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackCover
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Actual completed-node event index is determined by the CURRENT scanner. -/
lemma OriginalSequenceMapCompleted.current_events {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceMapCompleted start prior events sc root rootSlot) :
    goOut sc.tokens.toList []=(prior++events,[]) := by
  obtain ⟨_,_,_,_,_,_,_,state,_,coupled,_,_⟩:=current.route
  simpa only [coupled] using state.events

/-- Forgetting a nonempty VALUE event delta is refuted at the very SAME
scanner and original root. This includes anchor and alias deltas. -/
lemma OriginalSequenceMapCompleted.cannot_erase_value_events {start rootSlot : SurfPos}
    {prior leading valueEvents : List Event} {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceMapCompleted start prior (leading++valueEvents) sc root rootSlot)
    (nonempty : valueEvents≠[]) :
    ¬ OriginalSequenceMapCompleted start prior leading sc root rootSlot := by
  intro erased
  have same:=congrArg Prod.fst (current.current_events.symm.trans erased.current_events)
  have lengths:=congrArg List.length same
  simp only [List.length_append] at lengths
  have zero : valueEvents.length=0 := by omega
  exact nonempty (List.length_eq_zero_iff.mp zero)


end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
