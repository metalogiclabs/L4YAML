import Tests.Guards.Proofs.IffGapCensus
import Flow
namespace L4YAML.FlowValueReplay
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Proofs.Serialization.SerializationWellFormed
lemma refutes_given_acceptance (ha : accepted = true) : ¬ VerdictAll := fun hv => by
  unfold accepted at ha
  split at ha
  · rename_i ts docs hs hp
    exact illFormed (hv _ ts _ hs ⟨_, hp⟩ ((checkFrom_correct _ _).1 ha) trace)
  · cases ha
lemma not_verdict : ¬ VerdictAll := refutes_given_acceptance accepts
#print axioms refutes_given_acceptance
#print axioms not_verdict
end L4YAML.FlowValueReplay
