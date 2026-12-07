import ActualQuestionPush
import PairedSourceExecuted
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
set_option maxRecDepth 10000
namespace ActualQuestionExecuted
open RebuiltNestedFixture
lemma phase : QuestionSourcePairs start [] nested := by
  have bundle := (scanSeed_depth0 input).2.2.2.step rootStep
  exact PairedSourceExecuted.rootPhase.actual_question_push bundle walk flags.2.1
    (by simpa only [flags.1,Bool.false_eq_true,↓reduceIte] using dispatch) rightLanding

lemma closedPairs : MappingSourcePairs start closed ∧
    L4YAML.Proofs.RegisterWitness.markedCols closed = [0,2] := by
  have family := phase.sources.preprocess openWalk
  have raw := flow_open_dispatch_of_next openedStep zeroDepths.2.2 openPositive openWalk
  have clear : openPrep.allowDirectives = false := by native_decide
  simp only [clear,Bool.false_eq_true,↓reduceIte] at raw
  have openedFamily := family.flow_dispatch raw
  have closedZero : closed.flowLevel = 0 := by native_decide
  have path : FlowClosePath opened closed := .step middleStep middlePositive (.close closedStep closedZero)
  exact ⟨openedFamily.flow_path openPositive path,by native_decide⟩
end ActualQuestionExecuted
