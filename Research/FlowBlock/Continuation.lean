module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public section

/- Research boundary: this supplies the colon consumer for a NEW mapping.
It does not produce the key or the mapping route from scanner reachability.
Capstone path: colon_step -> ScanTraceGap.block -> scan_trace_of_gap -> Group 7.7.
-/
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

namespace FlowBlockResearch

/-- A newly opened mapping can consume an already completed grammatical key.
All nesting and properties are represented by the supplied TImplicitKey.
The route is retained from BEFORE the key, rather than recovered from a closed stream. -/
lemma newMapColonRoute {n : Nat} {sp_start sp sp_key sp_colon : SurfPos}
    {ev_pre ev_key : List Event}
    (route : ∀ finish events, TBlockMapEntries n sp finish events →
      TLYamlStream sp_start finish (ev_pre ++ events))
    (indent : SIndent n sp sp_key)
    (key : TImplicitKey sp_key sp_colon ev_key) :
    TPendingNode.IndicatorRoute sp_start sp_colon (ev_pre ++ ev_key) ':' := by
  refine .colon n ?_
  intro after finish events colon value
  have entry := TBlockMapEntry.implicitKeyNode n sp_key sp_colon after finish ev_key events key colon value
  simpa [List.append_assoc] using route finish (ev_key ++ events)
    (TBlockMapEntries.single n sp sp_key finish (ev_key ++ events) indent entry)

#print axioms newMapColonRoute
end FlowBlockResearch
