import SequenceMapTraceSource
import EventfulFlowImplicitKey
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.IndentStackCover
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Compose the real key delta and value into the original OPEN sequence
item continuation. The mapping tail AND every outer tail stay arbitrary.
The key events occur exactly once, between original leading and value;
no empty-event specialization or outer-frame closure is used. This is
an internal grammar operator: actual opening/source/flow production is
still owed by the operational producer that calls it. -/
lemma MapOpening.eventful_implicit_frames {sc : ScannerState}
    {parent child : Fin sc.indents.size} {slot first colon value ending : SurfPos}
    {leading keyEvents valueEvents : List Event} {outer : List FrameLevel}
    {P : SurfPos → Prop} {Q : SurfPos → List Event → Prop}
    (opening : MapOpening sc parent child slot first)
    (ordered : ∀ frame ∈ outer, frame.width≤width sc child)
    (surface : ∀ final, SBlockIndented (width sc parent) .blockIn slot final → KeyFrames P outer final)
    (trace : ∀ final actual, TBlockIndented (width sc parent) .blockIn slot final actual →
      TResumeFrames Q outer final (leading++actual))
    (key : TImplicitKey first colon keyEvents) (delimiter : GLit ':' colon value)
    (node : TBlockNode (width sc child+1) .blockOut value ending valueEvents)
    (nodeS : SBlockNode (width sc child+1) .blockOut value ending) :
    KeyFrames P (FrameLevel.map (width sc child)::outer) ending ∧
    TResumeFrames Q (FrameLevel.map (width sc child)::outer) ending ((leading++keyEvents)++valueEvents) := by
  constructor
  · refine .mapLevel _ _ ending ordered ?_
    intro final tail
    exact opening.sequence_frames surface final
      (.mk _ _ _ _ (.implicitKeyNode _ _ _ _ _ key.to_surface delimiter nodeS) tail)
  · refine .level _ _ ending ((leading++keyEvents)++valueEvents) ?_
    intro final tailEvents tail
    have mappingTail : TCompactMapTail (width sc child) ending final tailEvents := by
      simpa only [frameTail,FrameLevel.map,Bool.false_eq_true,ite_false] using tail
    have body : TCompactMap (width sc child) first final ((keyEvents++valueEvents)++tailEvents) :=
      .mk _ _ _ _ (keyEvents++valueEvents) tailEvents
        (.implicitKeyNode _ _ _ _ _ keyEvents valueEvents key delimiter node) mappingTail
    simpa only [List.append_assoc] using opening.trace_sequence_frames trace final _ body

/-- The open continuation above retains the original recursive source;
future map/outer tails are supplied by the eventual return, not silently
chosen as nil. The current event leading is the actual original leading
plus key, value and supplied future-tail events in that order. -/
lemma SeqSlotPair.eventful_map_completion {sc : ScannerState}
    {parent child : Fin sc.indents.size} {start slot first colon value ending final : SurfPos}
    {prior keyEvents valueEvents tailEvents : List Event}
    (original : SeqSlotPair start slot prior sc parent)
    (opening : MapOpening sc parent child slot first)
    (key : TImplicitKey first colon keyEvents) (delimiter : GLit ':' colon value)
    (node : TBlockNode (width sc child+1) .blockOut value ending valueEvents)
    (mappingTail : TCompactMapTail (width sc child) ending final tailEvents) :
    TLYamlStream start final (prior++keyEvents++valueEvents++tailEvents) := by
  have body : TCompactMap (width sc child) first final ((keyEvents++valueEvents)++tailEvents) :=
    .mk _ _ _ _ (keyEvents++valueEvents) tailEvents
      (.implicitKeyNode _ _ _ _ _ keyEvents valueEvents key delimiter node) mappingTail
  simpa only [List.append_assoc] using original.trace final _ (opening.traceSeqEmbed body)
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
