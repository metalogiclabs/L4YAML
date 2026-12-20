import Next
import L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML L4YAML.TokenParser L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse
namespace L4YAML.FlowValueReplay
lemma exact_iff : (∃ docs, parseYaml "?\n:[*x]:" = .ok docs) ↔
    ExactSurfaceLanguage "?\n:[*x]:" ∧ TraceWellFormed "?\n:[*x]:" := repaired
#print axioms exact_iff
#print axioms StreamBridge.blockExplicitValueAt_of_dispatch
end L4YAML.FlowValueReplay
