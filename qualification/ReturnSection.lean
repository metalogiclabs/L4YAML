import ReturnScalar
import ReturnOneStep
import CompleteTraceParserCensus
import ReturnFrontier
import ReturnSynthesis
open L4YAML.Tests.Guards.Section77Residual
open L4YAML.Tests.Guards.ReturnFrontier
open L4YAML.Tests.Guards.ReturnGuards
namespace L4YAML.Tests.Guards.ReturnSection

/- No assumption of stability. This is a decomposition and does not pay
   any of the outstanding census rows without the right-hand proofs. -/
lemma exact_frontier : Section77 ↔ Checks ∧ ∀ k, k ∈ remainingScans → AfterLoss k :=
  (section77_iff_scanner UniversalShape27.shape27 UniversalParserPaid.shapeAt_28
    CompleteParserCensus.shapeAt_30 CompleteParserCensus.shapeAt_36
    UniversalParserPaid.shapeAt_41 KeyContentComplete.traceAll_universal).trans all34

lemma stable_frontier (h : ReturnInduction.Stable) : Section77 ↔ Checks :=
  (section77_iff_scanner UniversalShape27.shape27 UniversalParserPaid.shapeAt_28
    CompleteParserCensus.shapeAt_30 CompleteParserCensus.shapeAt_36
    UniversalParserPaid.shapeAt_41 KeyContentComplete.traceAll_universal).trans (scanner_iff_checks h)

#print axioms exact_frontier

lemma one_step (h : ReturnLookahead.Openers) : Section77 ↔ Checks ∧
    ∀ k, k ∈ remainingScans → k≠33 → ReturnOneStep.NextAt k :=
  (section77_iff_scanner UniversalShape27.shape27 UniversalParserPaid.shapeAt_28
    CompleteParserCensus.shapeAt_30 CompleteParserCensus.shapeAt_36
    UniversalParserPaid.shapeAt_41 KeyContentComplete.traceAll_universal).trans (ReturnOneStep.all34 h)

#print axioms one_step
lemma zero_depth_scalars (h : ReturnScalar.Scalars) : Section77 ↔ Checks ∧
    ∀ k, k ∈ remainingScans → k≠33 → ReturnOneStep.NextAt k :=
  (section77_iff_scanner UniversalShape27.shape27 UniversalParserPaid.shapeAt_28
    CompleteParserCensus.shapeAt_30 CompleteParserCensus.shapeAt_36
    UniversalParserPaid.shapeAt_41 KeyContentComplete.traceAll_universal).trans (ReturnScalar.all34 h)

#print axioms stable_frontier
#print axioms zero_depth_scalars
end L4YAML.Tests.Guards.ReturnSection
