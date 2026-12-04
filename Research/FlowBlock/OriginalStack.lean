import L4YAML.Proofs.Scanner.FlowSync
namespace FlowOriginalStackResearch
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.EntryBoundaryLayout
  L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowIndentStable L4YAML.Proofs.IndentStackBase
  L4YAML.Proofs.ScannerAllowDirectives L4YAML.Proofs.ScannerContracts
  L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerFlowCollection
  L4YAML.Proofs.ScannerFlowStack


open L4YAML.Proofs.FlowSync

-- Classify actual effects on the stored reservation stack, not just its size.
def StackEffect (before after : Array SimpleKeyState) (outKey : SimpleKeyState) : Prop :=
  after = before ∨ (∃ saved, after = before.push saved) ∨
    (after = before.pop ∧ outKey = before.back?.getD {})

lemma sequenceOpen (s : ScannerState) :
    (scanFlowSequenceStart s).simpleKeyStack = s.simpleKeyStack.push s.simpleKey := by
  simp [scanFlowSequenceStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_simpleKeyStack, L4YAML.Proofs.ScannerCorrectness.emit_preserves_simpleKeyStack]

lemma mappingOpen (s : ScannerState) :
    (scanFlowMappingStart s).simpleKeyStack = s.simpleKeyStack.push s.simpleKey := by
  simp [scanFlowMappingStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_simpleKeyStack, L4YAML.Proofs.ScannerCorrectness.emit_preserves_simpleKeyStack]

lemma sequenceClose (s : ScannerState) :
    (scanFlowSequenceEnd s).simpleKeyStack = s.simpleKeyStack.pop ∧
    (scanFlowSequenceEnd s).simpleKey = s.simpleKeyStack.back?.getD {} := by
  simp [scanFlowSequenceEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_simpleKeyStack, L4YAML.Proofs.ScannerCorrectness.emit_preserves_simpleKeyStack]

lemma mappingClose (s : ScannerState) :
    (scanFlowMappingEnd s).simpleKeyStack = s.simpleKeyStack.pop ∧
    (scanFlowMappingEnd s).simpleKey = s.simpleKeyStack.back?.getD {} := by
  simp [scanFlowMappingEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_simpleKeyStack, L4YAML.Proofs.ScannerCorrectness.emit_preserves_simpleKeyStack]

lemma flowEffect (s : ScannerState) (c : Char) (s' : ScannerState)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) :
    StackEffect s.simpleKeyStack s'.simpleKeyStack s'.simpleKey := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact Or.inr (Or.inl ⟨_, sequenceOpen s⟩)
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
            exact Or.inr (Or.inr (sequenceClose s))
    · split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact Or.inr (Or.inl ⟨_, mappingOpen s⟩)
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                exact Or.inr (Or.inr (mappingClose s))
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i _ _ _ h_entry
                simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                exact Or.inl (scanFlowEntry_preserves_simpleKeyStack s _ h_entry)
          · simp at h

lemma actualStepEffect (s s' : ScannerState)
    (h : scanNextToken s = .ok (some s')) :
    StackEffect s.simpleKeyStack s'.simpleKeyStack s'.simpleKey := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  have h2 := preprocess_preserves_simpleKeyStack s s2 c h_pre
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact Or.inl ((dispatchStructural_preserves_simpleKeyStack s2 c _ (by assumption)).trans h2)
  · split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    have h3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).simpleKeyStack =
        s.simpleKeyStack := by
      split <;> exact h2
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      have he := flowEffect _ c _ (by assumption)
      rwa [h3] at he
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact Or.inl ((dispatchBlockIndicators_preserves_simpleKeyStack _ c _ (by assumption)).trans h3)
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact Or.inl ((dispatchContent_preserves_simpleKeyStack _ c _ (by assumption)).trans h3)

-- A real step leaving the final open flow level must restore the exact parked
-- record, not merely a record of equal width or line.
lemma singletonExit (s s' : ScannerState) (key : SimpleKeyState)
    (step : scanNextToken s = .ok (some s'))
    (parked : s.simpleKeyStack = #[key])
    (empty : s'.simpleKeyStack = #[]) :
    s'.simpleKey = key := by
  have h := actualStepEffect s s' step
  rw [parked, empty] at h
  rcases h with h | ⟨k,h⟩ | ⟨_, h⟩
  · have hs := congrArg Array.size h
    simp at hs
  · have hs := congrArg Array.size h
    simp at hs
  · simpa using h

#print axioms actualStepEffect
#print axioms singletonExit
end FlowOriginalStackResearch
