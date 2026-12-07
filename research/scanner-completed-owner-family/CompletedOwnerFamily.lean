import ActualOriginalFlow
import ActualAncestorColon
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The consequential common completed-key boundary. The TraceOwner
already contains BOTH S/T original key/continuations and recursive ancestry;
its surface projection is not stored a second time. Only actual current
marks and the exact live event prefix are used,no copied row/column list. -/
structure CompletedOwnerFamily (start : SurfPos) (live : List Event) (sc : ScannerState) : Prop where
  atKey : ∃ gram scan, ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
    ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, TraceOwner start gram live sc c
  state : ∃ block closed opened, DocBridge.TSLYamlStream start sc block closed opened [] ∧
    closed++opened=live

lemma CompletedTraceOrigins.owner_family {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : CompletedTraceOrigins start prior sc) (bundle : ScanBundle sc) :
    CompletedOwnerFamily start prior sc := by
  obtain ⟨gram,scan,corr,white,owners⟩ := phase.original_owners bundle
  obtain ⟨_,_,block,_,_,closed,opened,_,_,_,_,_,_,state,_,coupled⟩ := phase.phase.active
  exact ⟨⟨gram,scan,corr,white,fun c marked => (owners c marked).2⟩,block,closed,opened,state,coupled⟩

lemma CompletedValueTraceOrigins.owner_family {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : CompletedValueTraceOrigins start prior sc) : CompletedOwnerFamily start prior sc := by
  obtain ⟨gram,scan,corr,white,owners⟩ := phase.original_owners
  obtain ⟨block,_,closed,opened,state,_,_,coupled⟩ := phase.live
  exact ⟨⟨gram,scan,corr,white,fun c marked => (owners c marked).2⟩,block,closed,opened,state,coupled⟩

/-- Actual whole-flow completion supplies the SAME boundary as scalar/
sequence/value completion,with the actual emitted flow events in live. -/
lemma OriginalQuestionFlow.owner_family {start : SurfPos} {prior : List Event} {before after : ScannerState}
    (phase : OriginalQuestionFlow start prior before) (path : FlowClosePath before after) :
    ∃ events, CompletedOwnerFamily start (prior++events) after := by
  obtain ⟨depth,gram,events,corr,owners,coupled⟩ := phase.close_path path
  obtain ⟨_,block,_,closed,opened,p,state,_,_,_⟩ := depth.1
  have actual := Prod.mk.inj (state.events.symm.trans coupled)
  have exactState : DocBridge.TSLYamlStream start after block closed opened [] :=
    ⟨state.stream,by simpa only [actual.2] using state.events⟩
  exact ⟨events,⟨gram,gram,corr,.nil _,fun c marked => (owners c marked).2⟩,
    block,closed,opened,exactState,actual.1⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
