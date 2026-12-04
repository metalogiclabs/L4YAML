/- Before-proof target: remove the independent restored-column premise and
quantified grammatical no-break premise from the close/colon continuation.
Keep the saved key as a real scanner projection and read no-break from the
actual opening/closing character span. Incoming mapping origin remains owed. -/
module
public import Research.FlowBlock.SavedFlowKey
public import Research.FlowBlock.LocalKeySpan
public import Research.FlowBlock.MappingContinuation
public section
namespace FlowBlockResearch.FlowToColon
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open SavedFlowKey LocalKeySpan

/-- The mapping side frozen with the flow proof, including the complete saved
key's actual column. All indices are existing surface coordinates and events. -/
@[expose] def KeyMappingFlowAt (start keyStart base : SurfPos) (events : List Event)
    (sc : ScannerState) : Prop :=
  FlowInvAt start base events sc ∧ MappingOrigin start keyStart base events ∧
    FlowSync sc ∧ (baseKey sc).pos.col = keyStart.col

lemma preserve {start keyStart base : SurfPos} {events : List Event} {sc closed : ScannerState}
    (inv : KeyMappingFlowAt start keyStart base events sc)
    (step : scanNextToken sc = .ok (some closed)) (inside : 1 ≤ sc.flowLevel) :
    (1 ≤ closed.flowLevel → KeyMappingFlowAt start keyStart base events closed) ∧
    (closed.flowLevel = 0 → TDepth0 start closed ∧ ScanBundle closed ∧
      ClosedFlowAt start base events closed ∧ MappingOrigin start keyStart base events ∧
      closed.simpleKey.pos.col = keyStart.col) := by
  obtain ⟨flow,origin,sync,column⟩ := inv
  have saved := actualStep sc closed inside sync step
  have column' : (baseKey closed).pos.col = keyStart.col :=
    (congrArg (fun k : SimpleKeyState => k.pos.col) saved).trans column
  obtain ⟨keep,finish⟩ := flow_fold_step_pinned start base events sc closed step inside flow
  refine ⟨fun positive => ⟨keep positive,origin,FlowSync_scanNextToken sc closed sync step,column'⟩,?_⟩
  intro zero
  obtain ⟨depth,bundle,content⟩ := finish zero
  exact ⟨depth,bundle,content,origin,by simpa [baseKey,zero] using column'⟩

/-- The two actual production transitions: close the collection, then consume
its mapping colon. There is no supplied key, restored-column equation, or
abstract grammatical no-break premise. The executable local-span check remains
explicit until block reachability can supply it. -/
lemma closeThenColon {start keyStart base : SurfPos} {events : List Event}
    {sc closed out : ScannerState}
    (inv : KeyMappingFlowAt start keyStart base events sc)
    (closeStep : scanNextToken sc = .ok (some closed)) (inside : 1 ≤ sc.flowLevel)
    (zero : closed.flowLevel = 0)
    (localSpan : spanB base.chars (remaining closed) = true)
    (peek : closed.peek? = some ':')
    (colonStep : scanNextToken_dispatchBlockIndicators closed ':' = .ok (some out)) :
    TDepth0 start out := by
  obtain ⟨_,bundle,content,origin,column⟩ := (preserve inv closeStep inside).2 zero
  apply origin.thaw content bundle column _ peek colonStep
  intro finish corr
  apply spanB_noBreak
  simpa [remaining_corr corr] using localSpan

#print axioms preserve
#print axioms closeThenColon
end FlowBlockResearch.FlowToColon
