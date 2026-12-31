import L4YAML.Proofs.Output.EventPipelineAgreement
import L4YAML.Output.JsonIx

open L4YAML L4YAML.TokenParser L4YAML.TokenParser.Indexed L4YAML.Events L4YAML.Json

theorem marked_suffices (s : String)
    (h : parseYamlRawMarkedIx s = parseYamlRawMarked s) :
    parseYamlRawIx s = parseYamlRaw s ∧
    parseYamlIx s = parseYaml s ∧
    streamToEventsIx s = streamToEvents s ∧
    streamToJsonIx s = streamToJson s := by
  obtain ⟨hl,hi⟩ := EventPipelineAgreement.marked_raw_agreement s
  have hr : parseYamlRawIx s = parseYamlRaw s := by rw [← hi, ← hl, h]
  have hc : parseYamlIx s = parseYaml s := by
    unfold parseYamlIx parseYaml
    rw [hr] <;> cases parseYamlRaw s <;> rfl
  refine ⟨hr,hc,?_,?_⟩
  · unfold streamToEventsIx streamToEvents
    rw [h] <;> cases parseYamlRawMarked s <;> rfl
  · unfold streamToJsonIx streamToJson
    rw [hc] <;> cases parseYaml s <;> rfl

#print axioms marked_suffices
#print axioms EventPipelineAgreement.marked_raw_agreement

def eventsFor (s : String) : String :=
  match streamToEvents s with
  | .ok v => v
  | .error _ => ""
def jsonFor (s : String) : String :=
  match streamToJson s with
  | .ok v => v
  | .error _ => ""
#eval ["a\n", "--- a\n", "a\n...\n", "--- a\n...\n"].map fun s => (eventsFor s,jsonFor s)
#guard (["a\n", "--- a\n", "a\n...\n", "--- a\n...\n"].map eventsFor).eraseDups.length == 4
#guard (["a\n", "--- a\n", "a\n...\n", "--- a\n...\n"].map jsonFor).eraseDups.length == 1
