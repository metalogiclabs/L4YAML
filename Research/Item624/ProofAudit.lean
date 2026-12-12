import Lean
import Item624

open Lean L4YAML.Proofs.Item624
run_cmd do
  for n in [``indicator_stack, ``stop_at_last, ``stop_at_key, ``saved_slot] do
    let ax ← Lean.collectAxioms n
    unless ax.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) do
      throwError "Unexpected axiom for {n}: {ax}"
    logInfo m!"{n} {ax}"
