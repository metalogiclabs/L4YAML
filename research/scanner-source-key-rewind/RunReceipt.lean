module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Scanner

/- Operational part of the proposed accepted-run B/BF domain.  This says
   nothing about past reachability, grammar ownership, or assurance traces. -/
def RunReceipt (tokens : Array (Positioned YamlToken)) (sc : ScannerState) : Prop :=
  ∃ fuel, scanLoop sc fuel = .ok tokens

lemma RunReceipt.seed {input : String} {tokens : Array (Positioned YamlToken)}
    (accepted : scan input = .ok tokens) : RunReceipt tokens (StreamBridge.scanSeed input) := by
  exact ⟨(input.utf8ByteSize + 1) * 4, accepted⟩

lemma RunReceipt.step {tokens : Array (Positioned YamlToken)} {sc next : ScannerState}
    (receipt : RunReceipt tokens sc) (step : scanNextToken sc = .ok (some next)) :
    RunReceipt tokens next := by
  obtain ⟨fuel,run⟩ := receipt
  cases fuel with
  | zero => simp [scanLoop] at run
  | succ fuel => exact ⟨fuel, by simpa only [scanLoop,step] using run⟩

lemma RunReceipt.no_next_error {tokens : Array (Positioned YamlToken)} {sc : ScannerState}
    (receipt : RunReceipt tokens sc) (error : ScanError) : scanNextToken sc ≠ .error error := by
  intro refused
  obtain ⟨fuel,run⟩ := receipt
  cases fuel <;> simp [scanLoop,refused] at run

/-- Query actual next-token transitions for a refusal. This is a finite
    observation, not an alternative scanner budget or a grammar carrier. -/
def refusesWithin : Nat → ScannerState → Bool
  | 0, _ => false
  | n+1, sc => match scanNextToken sc with
    | .error _ => true
    | .ok none => false
    | .ok (some next) => refusesWithin n next

lemma RunReceipt.no_refusal {tokens : Array (Positioned YamlToken)} {sc : ScannerState}
    (receipt : RunReceipt tokens sc) (steps : Nat) : refusesWithin steps sc = false := by
  induction steps generalizing sc with
  | zero => rfl
  | succ steps ih =>
    unfold refusesWithin
    split
    · rename_i error refused
      exact (receipt.no_next_error error refused).elim
    · rfl
    · rename_i next step
      exact ih (receipt.step step)

end L4YAML.Proofs.Serialization.TraceOf
end
