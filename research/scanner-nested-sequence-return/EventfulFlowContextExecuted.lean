import EventfulFlowExecuted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
namespace EventfulFlowExecuted
/-- The execution-produced key is used by the open context operator.
The quantified opening/routes are an INTERNAL composition interface, not
assumed after-state evidence in an operational scanner transition. -/
lemma actualFrames (n b : Bool) (j : Fin 2) : ∃ (first colon value : SurfPos),
    ScannerSurfCorr (prep n b (keyIndex n j+4)) colon ∧ GLit ':' colon value ∧
    goOut (stage n b (keyIndex n j+4)).tokens.toList []=(beforeEvents j++[.defineAnchor "a"],[]) ∧
    ∀ (sc : ScannerState) (parent child : Fin sc.indents.size) (slot ending : SurfPos)
      (leading valueEvents : List Event) (outer : List L4YAML.Proofs.IndentStackCover.FrameLevel)
      (P : SurfPos → Prop) (Q : SurfPos → List Event → Prop),
      MapOpening sc parent child slot first →
      (∀ frame ∈ outer,frame.width≤width sc child) →
      (∀ final,SBlockIndented (width sc parent) .blockIn slot final → KeyFrames P outer final) →
      (∀ final actual,TBlockIndented (width sc parent) .blockIn slot final actual →
        TResumeFrames Q outer final (leading++actual)) →
      TBlockNode (width sc child+1) .blockOut value ending valueEvents →
      SBlockNode (width sc child+1) .blockOut value ending →
      KeyFrames P (L4YAML.Proofs.IndentStackCover.FrameLevel.map (width sc child)::outer) ending ∧
      TResumeFrames Q (L4YAML.Proofs.IndentStackCover.FrameLevel.map (width sc child)::outer)
        ending ((leading++[.defineAnchor "a"])++valueEvents) := by
  obtain ⟨first,colon,value,key,prepared,delimiter,_,events⟩ := actualKey n b j
  refine ⟨first,colon,value,prepared,delimiter,events,?_⟩
  intro sc parent child slot ending leading valueEvents outer P Q opening ordered surface trace node nodeS
  exact opening.eventful_implicit_frames ordered surface trace key delimiter node nodeS
end EventfulFlowExecuted
