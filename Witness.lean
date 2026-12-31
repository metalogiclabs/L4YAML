import L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.SerializationWellFormed
namespace Assurance

theorem traceWitness (s : String) :
    (ExactSurfaceLanguage s ∧ TraceWellFormed s) ↔
    ∃ ev, TraceOf s ev ∧ SerializationWellFormed ev ∧
      ∀ other, TraceOf s other → other = ev := by
  constructor
  · rintro ⟨⟨ev, ht⟩, hw⟩
    exact ⟨ev, ht, hw ev ht, fun _ h => traceOf_det h ht⟩
  · rintro ⟨ev, ht, hw, hu⟩
    exact ⟨⟨ev, ht⟩, fun other h => (hu other h).symm ▸ hw⟩

theorem pairedInput (accept spec : String → Prop) (base : ∀ s, accept s ↔ spec s)
    (edit : String → String) (s : String) :
    accept (edit s) ↔ spec (edit s) := base (edit s)

#print axioms traceWitness
#print axioms pairedInput
end Assurance
