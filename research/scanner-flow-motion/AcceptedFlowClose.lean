module
public import FlowMotionOpen
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Scanner
open StreamBridge
/-- A finite chain of actual next-token transitions, ending at the first
    outer flow close. Each intermediate after-state stays in flow. This
    records the real execution relation, not a second scanner or stack. -/
inductive FlowClosePath : ScannerState → ScannerState → Prop where
  | close {before after : ScannerState}
      (step : scanNextToken before = .ok (some after)) (zero : after.flowLevel = 0) :
      FlowClosePath before after
  | step {before next after : ScannerState}
      (step : scanNextToken before = .ok (some next)) (positive : 1 ≤ next.flowLevel)
      (rest : FlowClosePath next after) : FlowClosePath before after

/-- An accepted run already in flow must reach an actual outer close in
    its unchanged remaining scanLoop budget. No future syntax or route
    is assumed, and the accepted-future receipt survives at that state. -/
lemma RunReceipt.first_flow_close {tokens : Array (Positioned YamlToken)} {sc : ScannerState}
    (receipt : RunReceipt tokens sc) (positive : 1 ≤ sc.flowLevel) :
    ∃ closed, FlowClosePath sc closed ∧ RunReceipt tokens closed := by
  obtain ⟨fuel,run⟩ := receipt
  induction fuel generalizing sc with
  | zero => simp [scanLoop] at run
  | succ fuel ih =>
    cases actual : scanNextToken sc with
    | error error => simp [scanLoop,actual] at run
    | ok next => cases next with
      | none =>
        have isFlow : sc.flowLevel > 0 := by omega
        simp [scanLoop,actual,isFlow] at run
      | some next =>
        have future : scanLoop next fuel = .ok tokens := by
          simpa only [scanLoop,actual] using run
        by_cases zero : next.flowLevel = 0
        · exact ⟨next,.close actual zero,⟨fuel,future⟩⟩
        · have nextPositive : 1 ≤ next.flowLevel := by omega
          obtain ⟨closed,path,receipt⟩ := ih nextPositive future
          exact ⟨closed,.step actual nextPositive path,receipt⟩

namespace StreamBridge

lemma FlowMotion.close_path {start base : L4YAML.Surface.SurfPos} {prior : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    {before after : ScannerState} (motion : FlowMotion start base prior before)
    (positive : 1 ≤ before.flowLevel) (path : FlowClosePath before after) :
    SDepth0 start after ∧ ClosedFlowAt base prior after := by
  induction path with
  | close step zero => exact (motion.step step positive).2 zero
  | step step nextPositive rest ih =>
    exact ih ((motion.step step positive).1 nextPositive) nextPositive

/-- Actual future flow content, cursor and event coupling from the real
    accepted execution. The outer semantic FlowRoute is deliberately not
    a premise or an output: its original-context production remains debt. -/
lemma FlowMotion.accepted_close {start base : L4YAML.Surface.SurfPos} {prior : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    {tokens : Array (Positioned YamlToken)} {sc : ScannerState}
    (motion : FlowMotion start base prior sc) (positive : 1 ≤ sc.flowLevel)
    (receipt : RunReceipt tokens sc) :
    ∃ closed, FlowClosePath sc closed ∧ RunReceipt tokens closed ∧
      SDepth0 start closed ∧ ClosedFlowAt base prior closed := by
  obtain ⟨closed,path,future⟩ := receipt.first_flow_close positive
  exact ⟨closed,path,future,motion.close_path positive path⟩
end StreamBridge
end L4YAML.Proofs.Serialization.TraceOf
end
