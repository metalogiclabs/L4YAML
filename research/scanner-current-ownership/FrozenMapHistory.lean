module
public import MapQuestionFrame
public import L4YAML.Proofs.Scanner.FlowSync
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed

/- The frozen semantic component of the question-map case.  It keeps the
   original source context and marked map level, not the opening-time
   ScannerState, cursor, live key register or event accumulator.  This is
   not BF: live key/value syntax and its flow/event coupling remain open. -/
def FrozenMapHistory (start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ first question slot prior past,
    question.col = sc.currentIndent.toNat ∧
    0 ≤ sc.currentIndent ∧
    sc.indents.back?.map IndentEntry.isSequence = some false ∧
    sc.pendingKeys[sc.indents.size-1]?.join.isSome = true ∧
    GLit '?' question slot ∧
    TMapPrefix sc.currentIndent.toNat first question past ∧
    (∀ e events, TCompactMap sc.currentIndent.toNat first e events →
      TLYamlStream start e (prior ++ events))

lemma FrozenMapHistory.of_question {start : SurfPos} {sc : ScannerState}
    (frame : MapQuestionFrame start sc) : FrozenMapHistory start sc := by
  obtain ⟨first,question,slot,_,_,_,prior,past,width,nonnegative,_,present,mapping,mark,
    lit,_,history,original,_⟩ := frame
  refine ⟨first,question,slot,prior,past,width,nonnegative,mapping,?_,lit,history,original⟩
  simpa only [mark,Option.join_some] using present

lemma FrozenMapHistory.transport {start : SurfPos} {before after : ScannerState}
    (frame : FrozenMapHistory start before)
    (indents : after.indents = before.indents) (marks : after.pendingKeys = before.pendingKeys) :
    FrozenMapHistory start after := by
  obtain ⟨first,question,slot,prior,past,width,nonnegative,mapping,marked,lit,history,original⟩ := frame
  have current : after.currentIndent = before.currentIndent := by
    simp only [ScannerState.currentIndent,indents]
  exact ⟨first,question,slot,prior,past,by simpa only [current] using width,
    by simpa only [current] using nonnegative,
    by simpa only [indents] using mapping,
    by simpa only [indents,marks] using marked,lit,
    by simpa only [current] using history,by simpa only [current] using original⟩

lemma FrozenMapHistory.preprocess_flow {start : SurfPos} {before after : ScannerState} {c : Char}
    (frame : FrozenMapHistory start before) (inFlow : before.inFlow = true)
    (step : scanNextToken_preprocess before = .ok (some (after,c))) :
    FrozenMapHistory start after :=
  frame.transport (L4YAML.Proofs.FlowIndentStable.preprocess_indents_of_inFlow inFlow step)
    (L4YAML.Proofs.PendingKeysStable.preprocess_pendingKeys_of_inFlow inFlow step)

lemma FrozenMapHistory.flow_dispatch {start : SurfPos} {before after : ScannerState} {c : Char}
    (frame : FrozenMapHistory start before)
    (step : scanNextToken_dispatchFlowIndicators before c = .ok (some after)) :
    FrozenMapHistory start after :=
  frame.transport (L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents step)
    (L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys step)

lemma structural_flow_pendingKeys (s : ScannerState) (c : Char) (s' : ScannerState)
    (hin : s.inFlow = true) (h : scanNextToken_dispatchStructural s c = .ok (some s')) :
    s'.pendingKeys = s.pendingKeys := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, Except.bind, pure, Except.pure, hin, Bool.and_true, Bool.true_and] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i h_no_marker
      split at h
      · rename_i h_ds; simp_all
      · split at h
        · rename_i h_de; simp_all
        · split at h
          · cases hd : scanDirective s with
            | ok sd =>
              rw [hd] at h
              simp only [Except.ok.injEq, Option.some.injEq] at h
              subst h
              exact L4YAML.Proofs.PendingKeysStable.scanDirective_preserves_pendingKeys hd
            | error e => rw [hd] at h; simp at h
          · simp at h

/-- Every actual step taken inside flow preserves the stored block marks,
    including the step that closes the outermost flow collection. -/
lemma flow_step_pendingKeys (s s' : ScannerState) (hin : s.inFlow = true)
    (h : scanNextToken s = .ok (some s')) : s'.pendingKeys = s.pendingKeys := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i s2 c h_pre
  have hi2 : s2.pendingKeys = s.pendingKeys :=
    L4YAML.Proofs.PendingKeysStable.preprocess_pendingKeys_of_inFlow hin h_pre
  have hin2 : s2.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s s2 c h_pre]
    exact hin
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    rw [structural_flow_pendingKeys s2 c _ hin2 (by assumption)]; exact hi2
  · split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    have hin3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).inFlow = true := by
      split <;> exact hin2
    have hi3 : (if s2.allowDirectives = true then
        { s2 with allowDirectives := false, documentEverStarted := true } else s2).pendingKeys
          = s.pendingKeys := by
      split <;> exact hi2
    split at h <;> (try (simp at h; done))
    split at h
    · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      rw [L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys (by assumption)]
      exact hi3
    · split at h <;> (try (simp at h; done))
      split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        rw [L4YAML.Proofs.PendingKeysStable.dispatchBlockIndicators_preserves_pendingKeys hin3 (by assumption)]
        exact hi3
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        rw [L4YAML.Proofs.PendingKeysStable.dispatchContent_preserves_pendingKeys hin3 (by assumption)]
        exact hi3

lemma FrozenMapHistory.flow_step {start : SurfPos} {before after : ScannerState}
    (frame : FrozenMapHistory start before) (inFlow : before.inFlow = true)
    (step : scanNextToken before = .ok (some after)) : FrozenMapHistory start after :=
  frame.transport (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after inFlow step)
    (flow_step_pendingKeys before after inFlow step)

end L4YAML.Proofs.Serialization.TraceOf
end
