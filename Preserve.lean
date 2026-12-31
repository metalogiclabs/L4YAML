import L4YAML.Proofs.Output.EventPipelineAgreement
import Erase
open L4YAML L4YAML.TokenParser L4YAML.Events
namespace OutputAudit

-- This interface specifies all returned documents, in order, relative to
-- the marked reader. It cannot certify the marked reader or compose in isolation.
def matchesMarked (p : String → Result) : Prop :=
  ∀ (s : String) (docs : Array MarkedDoc), parseYamlRawMarked s = .ok docs →
    p s = .ok ((docs.map MarkedDoc.doc).map YamlDocument.compose)

theorem real : matchesMarked parseYaml := by
  intro s docs h
  unfold parseYaml
  rw [← (EventPipelineAgreement.marked_raw_agreement s).1, h]
  rfl

theorem countPreserved {p : String → Result} (hp : matchesMarked p)
    {s : String} {docs : Array MarkedDoc} (h : parseYamlRawMarked s = .ok docs) :
    count (p s) = some docs.size := by
  rw [hp s docs h]
  simp [count]

theorem rejectsErasure : ¬ matchesMarked (fun s => erase (parseYaml s)) := by
  intro hp
  have good := differs.1
  have bad := differs.2
  cases h : parseYamlRawMarked "a" with
  | error e =>
    unfold parseYaml at good
    rw [← (EventPipelineAgreement.marked_raw_agreement "a").1, h] at good
    contradiction
  | ok docs =>
    have eq := (real "a" docs h).trans (hp "a" docs h).symm
    have absurdEq := good.symm.trans ((congrArg count eq).trans bad)
    cases absurdEq

#print axioms real
#print axioms countPreserved
#print axioms rejectsErasure
end OutputAudit
