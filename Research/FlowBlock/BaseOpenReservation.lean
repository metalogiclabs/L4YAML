import L4YAML.Proofs.Scanner.FlowSync
import L4YAML.Proofs.Production.StreamAccum
namespace FlowBaseOpenResearch
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.EntryBoundaryLayout
  L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowIndentStable L4YAML.Proofs.IndentStackBase
  L4YAML.Proofs.ScannerAllowDirectives L4YAML.Proofs.ScannerContracts
  L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerFlowCollection
  L4YAML.Proofs.ScannerFlowStack


open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.StreamAccum

-- At a successful transition from depth zero to positive depth, the dispatcher
-- must push the actual incoming reservation, not just an existential record.
lemma dispatchOpen (s out : ScannerState) (c : Char)
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some out))
    (zero : s.flowLevel = 0) (positive : 0 < out.flowLevel) :
    out.simpleKeyStack = s.simpleKeyStack.push s.simpleKey := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    exact scanFlowSequenceStart_stack_pushed s
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · have hpos : 0 < s.flowLevel := Nat.pos_of_ne_zero (by simp_all)
            omega
    · split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact scanFlowMappingStart_stack_pushed s
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · have hpos : 0 < s.flowLevel := Nat.pos_of_ne_zero (by simp_all)
                omega
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i _ _ _ h_entry
                simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
                have hf := L4YAML.Proofs.ScannerFlowCollection.scanFlowEntry_preserves_flowLevel s _ h_entry
                omega
          · simp at h

lemma actualOpen (s out : ScannerState)
    (h : scanNextToken s = .ok (some out))
    (zero : s.flowLevel = 0) (positive : 0 < out.flowLevel)
    (sync : FlowSync s) :
    ∃ p c, scanNextToken_preprocess s = .ok (some (p,c)) ∧
      out.simpleKeyStack = #[p.simpleKey] := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  have hF2 := FlowSync_preprocess s s2 c h_pre sync
  have hf2 := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s s2 c h_pre
  have hz2 : s2.flowLevel = 0 := hf2.trans zero
  have hs2 : s2.simpleKeyStack.size = 0 := by
    obtain ⟨a,b⟩ := hF2
    omega
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    have hf := dispatchStructural_preserves_flowLevel s2 c _ (by assumption)
    omega
  · split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    let s3 := if s2.allowDirectives = true then
      {s2 with allowDirectives := false, documentEverStarted := true} else s2
    have hz3 : s3.flowLevel = 0 := by unfold s3; split <;> exact hz2
    have hk3 : s3.simpleKey = s2.simpleKey := by unfold s3; split <;> rfl
    have hs3 : s3.simpleKeyStack.size = 0 := by unfold s3; split <;> exact hs2
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      have he := dispatchOpen s3 _ c (by assumption) hz3 positive
      have hempty : s3.simpleKeyStack = #[] := by
        apply Array.eq_empty_iff_size_eq_zero.mpr
        exact hs3
      exact ⟨s2,c,h_pre,by rw [he,hempty,hk3]; rfl⟩
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        have hf := dispatchBlockIndicators_preserves_flowLevel s3 c _ (by assumption)
        omega
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        have hf := dispatchContent_preserves_flowLevel s3 c _ (by assumption)
        omega

-- A behind-opening reservation is inherited, even for a property prefix.
lemma origin_of_behind {s out p : ScannerState} {c : Char}
    (h : scanNextToken s = .ok (some out))
    (pre : scanNextToken_preprocess s = .ok (some (p,c)))
    (zero : s.flowLevel = 0) (positive : 0 < out.flowLevel)
    (sync : FlowSync s) (behind : p.simpleKey.pos.offset < p.offset) :
    out.simpleKeyStack = #[s.simpleKey] := by
  obtain ⟨q,d,hq,hstack⟩ := actualOpen s out h zero positive sync
  rw [pre] at hq
  cases hq
  rcases preprocess_some_savedKey_shape pre with ⟨_,fresh⟩ | inherited
  · have he := congrArg YamlPos.offset fresh
    change p.simpleKey.pos.offset = p.offset at he
    omega
  · rw [inherited] at hstack
    exact hstack

#print axioms dispatchOpen
#print axioms actualOpen
#print axioms origin_of_behind
end FlowBaseOpenResearch
