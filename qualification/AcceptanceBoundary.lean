import Tests.Guards.Proofs.AcceptanceRows
open L4YAML L4YAML.TokenParser
open Tests.Guards.AcceptanceRows

namespace AcceptanceBoundary

def witness : String := "!h!x value\n"

-- Exact public runtime observations, including both scanner APIs.
lemma observed :
    (Scanner.scan witness).isOk = true ∧
    (Scanner.scanFiltered witness).isOk = true ∧
    (parseYaml witness).isOk = false := by
  native_decide

lemma distinct : ¬ Grammar witness := by
  intro hg
  obtain ⟨ds, hd⟩ := (scanner_boundary Grammar).mp (fun _ h => h) witness hg
  have rejected := observed.2.2
  rw [hd] at rejected
  contradiction

lemma cannot_strengthen_raw :
    ¬ (∀ x : String, (Scanner.scan x).isOk = true → Grammar x) := by
  intro h
  exact distinct (h witness observed.1)

lemma cannot_strengthen_filtered :
    ¬ (∀ x : String, (Scanner.scanFiltered x).isOk = true → Grammar x) := by
  intro h
  exact distinct (h witness observed.2.1)

-- Positive control: supply the missing document-scoped declaration.
#guard (Scanner.scan "%TAG !h! tag:example.com,2026:\n---\n!h!x value\n").isOk
#guard (Scanner.scanFiltered "%TAG !h! tag:example.com,2026:\n---\n!h!x value\n").isOk
#guard (parseYaml "%TAG !h! tag:example.com,2026:\n---\n!h!x value\n").isOk

#print axioms observed
#print axioms distinct
#print axioms cannot_strengthen_raw
#print axioms cannot_strengthen_filtered
end AcceptanceBoundary
