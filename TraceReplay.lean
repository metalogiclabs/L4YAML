import KeyContentComplete
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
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
end TraceReplay
