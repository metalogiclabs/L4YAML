import MapSourceFlowPath
import ImplicitHistoryFixture
import RightOpeningMetadata
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace MotionActualFixture
open ImplicitHistoryFixture
lemma openedFound : (scanNextToken afterColon).toOption.join.isSome := by native_decide
def opened := (scanNextToken afterColon).toOption.join.getD seed
lemma openedStep : scanNextToken afterColon = .ok (some opened) := result_default_eq _ openedFound seed
lemma zeroDepths : seed.flowLevel = 0 ∧ afterKey.flowLevel = 0 ∧ afterColon.flowLevel = 0 := by native_decide
lemma positive : 1 ≤ opened.flowLevel := by native_decide
lemma beforeS : SDepth0 start afterColon := by
  have initial := scanSeed_depth0 input
  have keyS := initial.2.2.1.step keyStep zeroDepths.1 zeroDepths.2.1 initial.2.2.2
  exact keyS.step colonStep zeroDepths.2.1 zeroDepths.2.2 (initial.2.2.2.step keyStep)
lemma actualMotion : FlowMotion start opening [] opened :=
  FlowMotion.open openedStep zeroDepths.2.2 positive openWalk openCorr openEvents beforeS
    (by native_decide) (((scanSeed_depth0 input).2.2.2.step keyStep).step colonStep)
lemma sourceAtOpen : ∃ level : Fin opened.indents.size,
    level.val = 1 ∧ MapSource start opening opened level := by
  have arrays : openPrep.indents = afterColon.indents := by native_decide
  let prepLevel : Fin openPrep.indents.size := ⟨mapRow.val,by rw [arrays]; exact mapRow.isLt⟩
  have row : openPrep.indents[prepLevel] = afterColon.indents[mapRow] := by simp only [arrays]; rfl
  have source := advancedSourceS.preprocess openWalk row
  have raw := flow_open_dispatch_of_next openedStep zeroDepths.2.2 positive openWalk
  have clear : openPrep.allowDirectives = false := by native_decide
  simp only [clear,Bool.false_eq_true,↓reduceIte] at raw
  obtain ⟨level,same,original⟩ := source.flow_dispatch raw
  exact ⟨level,same,original⟩

/-- The actual accepted execution supplies future closed syntax and its
    event/cursor certificate, preserving the same original history source
    at the same real row. No kernel-written future key, outer route,
    after source or desired close state is an input. -/
lemma underRunActualFuture : OpenUnderRun start afterColon openPrep '[' ∧
    ∃ (closed : ScannerState) (level : Fin closed.indents.size),
      FlowClosePath opened closed ∧ RunReceipt fullTokens closed ∧
      SDepth0 start closed ∧ ClosedFlowAt opening [] closed ∧ level.val = 1 ∧
      MapSource start opening closed level ∧
      (∀ e events, TCompactMap 0 opening e events → TLYamlStream start e events) := by
  obtain ⟨closed,path,future,surface,syntaxAtClose⟩ :=
    actualMotion.accepted_close positive (acceptedFuture.step openedStep)
  obtain ⟨old,oldIndex,source⟩ := sourceAtOpen
  obtain ⟨level,same,original⟩ := source.flow_path positive path
  exact ⟨actualUnderRun,closed,level,path,future,surface,syntaxAtClose,same.trans oldIndex,
    original,advancedTraceContext⟩
end MotionActualFixture
