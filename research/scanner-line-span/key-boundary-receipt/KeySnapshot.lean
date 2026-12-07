import FlowPathSpan
import Lean
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness
set_option autoImplicit false
namespace L4YAML.Proofs.KeySnapshot

-- Negative control: active-register equality is the wrong invariant.
lemma sequence_open_changes_live_key (s : ScannerState)
    (live : s.simpleKey.possible = true) :
    (scanFlowSequenceStart s).simpleKey ≠ s.simpleKey := by
  intro eq
  have cleared := scanFlowSequenceStart_simpleKey_cleared s
  rw [eq, live] at cleared
  cases cleared

lemma mapping_open_changes_live_key (s : ScannerState)
    (live : s.simpleKey.possible = true) :
    (scanFlowMappingStart s).simpleKey ≠ s.simpleKey := by
  intro eq
  have cleared := scanFlowMappingStart_simpleKey_cleared s
  rw [eq, live] at cleared
  cases cleared

lemma sequence_open_snapshot (s : ScannerState) :
    (scanFlowSequenceStart s).simpleKeyStack.back? = some s.simpleKey := by
  rw [scanFlowSequenceStart_stack_pushed]
  simp

lemma mapping_open_snapshot (s : ScannerState) :
    (scanFlowMappingStart s).simpleKeyStack.back? = some s.simpleKey := by
  rw [scanFlowMappingStart_stack_pushed]
  simp

-- Only the top saved-key lookup matters to either actual closing operation.
-- Tokens, cursor, active inner key, grammar and events are irrelevant here.
lemma sequence_close_snapshot {s : ScannerState} {key : SimpleKeyState}
    (top : s.simpleKeyStack.back? = some key) :
    (scanFlowSequenceEnd s).simpleKey = key := by
  rw [scanFlowSequenceEnd_simpleKey_restored, top]
  rfl

lemma mapping_close_snapshot {s : ScannerState} {key : SimpleKeyState}
    (top : s.simpleKeyStack.back? = some key) :
    (scanFlowMappingEnd s).simpleKey = key := by
  rw [scanFlowMappingEnd_simpleKey_restored, top]
  rfl

-- Clearing can erase a key, but it cannot change a surviving key's identity.
lemma surviving_clear_identity (s : ScannerState)
    (live : (scanValueClearKey s).simpleKey.possible = true) :
    (scanValueClearKey s).simpleKey = s.simpleKey := by
  unfold scanValueClearKey at live ⊢
  split <;> simp_all
  all_goals repeat first | split | split at live | simp_all

lemma surviving_original_line {s : ScannerState} {key : SimpleKeyState} {line : Nat}
    (identity : s.simpleKey = key) (origin : key.pos.line = line)
    (live : (scanValueClearKey s).simpleKey.possible = true) :
    (scanValueClearKey s).simpleKey.pos.line = line := by
  rw [surviving_clear_identity s live, identity, origin]

end L4YAML.Proofs.KeySnapshot

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants do
    if (`L4YAML.Proofs.KeySnapshot).isPrefixOf name && info.isTheorem then
      let axioms ← Lean.collectAxioms name
      unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound]).contains do
        throwError "Nonstandard snapshot dependency: {name}"
      count := count + 1
  unless count == 8 do throwError "Expected eight snapshot lemmas; got {count}"
  Lean.logInfo "Key snapshot boundary PASS: 8 standard-only lemmas; active-register invariant refuted. Universal path/preprocessing identity remains OPEN."
