import L4YAML.Proofs.Output.EmitterScannability.FlowStackChain
import L4YAML.Proofs.Output.EmitterScannability.ScanSteps
open L4YAML L4YAML.Scanner L4YAML.Proofs.EmitterScannability
namespace ImplicitKeyAudit

/-- A structural witness against applying the old flow lemma without a width premise.
    No reachability claim. -/
private def state : ScannerState := {
  input := "", inputEnd := 0, col := 1025, flowLevel := 1, flowStack := #[true],
  simpleKeyStack := #[{}], simpleKey := {possible := true, pos := ⟨0,0,0⟩} }

theorem missingPremise :
    ∃ s : ScannerState, s.WellFormed ∧ s.inFlow = true ∧ s.explicitKeyLine = none ∧
      SavedKeyAtEntryBoundary s ∧ EndLineOnLine s ∧ flowGluedCollectionValue s = false ∧
      scanValueValidate s = .error (.invalidImplicitKey s.line) := by
  refine ⟨state, ?_, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · simp [ScannerState.WellFormed, state]
  · intro h
    exact False.elim (Nat.lt_irrefl 0 h)
  · exact fun _ => ⟨rfl, rfl⟩

theorem flowValidation (s : ScannerState)
    (hf : s.inFlow = true) (he : s.explicitKeyLine = none)
    (hb : SavedKeyAtEntryBoundary s) (hl : EndLineOnLine s)
    (hg : flowGluedCollectionValue s = false) :
    scanValueValidate s = .ok () ↔
      (s.simpleKey.possible → s.isInFlowSequence → s.col ≤ s.simpleKey.pos.col + 1024) := by
  refine ⟨?_, fun hw => scanValueValidate_ok_of_flow_allTokensOnLine s hf he hb hl hw hg⟩
  intro ok hp hs
  by_cases h : s.col ≤ s.simpleKey.pos.col + 1024
  · exact h
  · unfold scanValueValidate at ok
    have hit : (s.simpleKey.possible && (!s.inFlow || (s.isInFlowSequence && s.explicitKeyLine.isNone))
        && (s.simpleKey.pos.line != s.line || s.col > s.simpleKey.pos.col + 1024)) = true := by
      simp [hp, hs, he, Nat.lt_of_not_ge h]
    simp only [hit, ↓reduceIte] at ok
    contradiction

/-- At the same nesting depth as an opening brace, a chain that never
    leaves that mapping does not need a bound on its rendered keys. -/
theorem afterOpeningBrace (before s : ScannerState) {n : Nat}
    (chain : FlowMonoChain (scanFlowMappingStart before).flowLevel
      (scanFlowMappingStart before) n s)
    (level : s.flowLevel = (scanFlowMappingStart before).flowLevel)
    (hf : s.inFlow = true) (he : s.explicitKeyLine = none)
    (hb : SavedKeyAtEntryBoundary s) (hl : EndLineOnLine s)
    (hg : flowGluedCollectionValue s = false) :
    scanValueValidate s = .ok () := by
  apply (flowValidation s hf he hb hl hg).mpr
  intro _ hs
  unfold ScannerState.isInFlowSequence at hs
  rw [chain.flowStack_eq rfl level] at hs
  simp [scanFlowMappingStart] at hs

#print axioms afterOpeningBrace
#print axioms flowValidation
#print axioms missingPremise
end ImplicitKeyAudit
