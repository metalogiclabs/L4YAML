import Tests.Guards.Proofs.TraceOrigin.KeyContentComplete
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards L4YAML.Tests.Guards.TraceSidesCensus
namespace TraceReplay
theorem three (input : String) : SideKey input ∧ SideAheadRest input ∧ SideCloseKeyRest input :=
  (CloseKeyRoute.remaining_key_demand_iff input).mp
    (KeyContentComplete.remaining_key_demand_all input)
theorem key : SideAll SideKey := fun i _ _ _ => (three i).1
theorem ahead : SideAll SideAheadRest := fun i _ _ _ => (three i).2.1
theorem closeKey : SideAll SideCloseKeyRest := fun i _ _ _ => (three i).2.2
#print axioms key
#print axioms ahead
#print axioms closeKey
#print axioms PropertyDoubleOrigin.indicator_origin_frames
#print axioms KeyContentComplete.traceAll_universal
theorem indicator : SideAll PropertyOriginFold.IndicatorFrontierOrigin :=
  fun i _ _ _ => PropertyDoubleOrigin.indicator_frontier_origin_closed i

theorem trace : IffGapCensus.TraceAll :=
  PropertyOriginFold.traceAll_of_origin_residual contentRest_all indicator
    (fun i _ _ _ => (CloseKeyRoute.remaining_key_demand_iff i).mpr (three i))

theorem universal (i : String) : ∃ B BF, ScanTraceGap B BF i :=
  PropertyOriginFold.scanTraceGap_of_origin_residual
    (ContentTransports.sideContentRest i)
    (PropertyDoubleOrigin.indicator_frontier_origin_closed i)
    (KeyContentComplete.remaining_key_demand_all i)
#print axioms universal
#print axioms indicator
#print axioms trace
end TraceReplay
