import FlowCommentCountermodel
import Tests.Guards.Proofs.IffGapCensus
open L4YAML
open L4YAML.Tests.Guards.FlowCommentCountermodel
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.FlowCommentRefutedLeaf
lemma scans_zero_false : ¬ ScansAt 0 := by
  intro h
  exact h input (.tabInIndentation 1 0) scanner_refuses rfl exact_member

#print axioms scans_zero_false
end L4YAML.Tests.Guards.FlowCommentRefutedLeaf
