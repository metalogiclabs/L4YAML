module
import all Research.FlowBlock.Depth0CurrentPark
import all Research.FlowBlock.Depth0FoldFacts
import all Research.FlowBlock.Depth0IndicatorOpen
import all Research.FlowBlock.Depth0DocEndConsumer
import all Research.FlowBlock.Depth0ParkConsumer
import all Research.FlowBlock.Depth0QuestionPark
import all L4YAML.Proofs.Serialization.TraceOf.StreamBridge
import all L4YAML.Proofs.Production.StreamAccum
import all L4YAML.Proofs.Production.StructureProduction
import all L4YAML.Proofs.Production.ScalarProduction
import all L4YAML.Proofs.Scanner.ScannerProofs
import all L4YAML.Proofs.Scanner.ScannerPlainContent
import all L4YAML.Proofs.Scanner.ScannerPlainScalar
import all L4YAML.Proofs.Scanner.BlockScalarIndentFloor
public meta import L4YAML.CapstoneAttr
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
#print axioms open_unwind_events
#print axioms open_save_events
#print axioms open_preprocess_events
#print axioms flow_open_step
#print axioms scanLoop_trace_of_gap
open Lean Elab Command in
run_cmd do
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``open_unwind_events, ``open_save_events, ``open_preprocess_events] do
    for a in (← liftCoreM (collectAxioms n)) do
      unless standard.contains a do
        throwError "Unexpected transport axiom in {n}: {a}"
  let mut checked : NameSet := {}
  for n in [``flow_open_step, ``scanLoop_trace_of_gap,
      ``FlowBlockResearch.Depth0ParkConsumer.emptyTraceStack,
      ``FlowBlockResearch.Depth0ParkConsumer.actualParkFacts,
      ``FlowBlockResearch.Depth0ParkConsumer.openAfterQuestion,
      ``FlowBlockResearch.Depth0QuestionPark.question_park,
      ``FlowBlockResearch.Depth0DocEndConsumer.route_of_preprocess,
      ``FlowBlockResearch.Depth0DocEndConsumer.marker_payment,
      ``FlowBlockResearch.Depth0DocEndConsumer.actualMarkerFacts,
      ``FlowBlockResearch.Depth0DocEndConsumer.openAfterMarker,
      ``FlowBlockResearch.Depth0IndicatorOpen.openAfterDash,
      ``FlowBlockResearch.Depth0IndicatorOpen.openAfterColon,
      ``FlowBlockResearch.Depth0FoldFacts.questionFacts,
      ``FlowBlockResearch.Depth0FoldFacts.dashFacts,
      ``FlowBlockResearch.Depth0FoldFacts.colonFacts,
      ``FlowBlockResearch.Depth0CurrentPark.route_or_residual,
      ``FlowBlockResearch.Depth0CurrentPark.current_route_or_residual,
      ``FlowBlockResearch.Depth0CurrentPark.open_or_debt,
      ``FlowBlockResearch.Depth0CurrentPark.s_geometry_or_residual,
      ``FlowBlockResearch.Depth0CurrentPark.open_or_width_debt,
      ``FlowBlockResearch.Depth0CurrentPark.bareFactsFromCurrent,
      ``FlowBlockResearch.Depth0CurrentPark.markerFactsFromCurrent,
       ``FlowBlockResearch.Depth0CurrentPark.current_open_or_remaining,
      ``FlowBlockResearch.Depth0CurrentPark.completedTail_not_openParked,
      ``FlowBlockResearch.Depth0CurrentPark.s_residual_live,
      ``FlowBlockResearch.Depth0CurrentPark.s_marker_payment,
      ``FlowBlockResearch.Depth0CurrentPark.current_open_or_live_debt] do
    for a in (← liftCoreM (collectAxioms n)) do
      if standard.contains a then continue
      if checked.contains a then continue
      unless (← liftCoreM (L4YAML.replayBooleanAxiom a)) do
        throwError "Unvalidated axiom in {n}: {a}"
      checked := checked.insert a
      logInfo m!"Replayed {a}"
  logInfo m!"Actual park consumer audit passed: {checked.toList.length} inherited claims independently replayed"
