module
public import FrozenRootQuestion
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.EntryBoundaryLayout

/-- A walk strictly right of the old top pops no rows. If the live key's
    column is at or below that top, the stale-key hook also changes no
    pending slots. These are actual metadata conclusions, not premises. -/
lemma preprocess_arrays_of_right {before prep : ScannerState} {c : Char}
    (step : scanNextToken_preprocess before = .ok (some (prep,c)))
    (keyTop : before.explicitKeyCol ≤ before.currentIndent)
    (right : before.currentIndent < (prep.col : Int)) :
    prep.indents = before.indents ∧ prep.pendingKeys = before.pendingKeys := by
  obtain ⟨u,skipped,skip,final,cases⟩ := preprocess_save_elim step
  have skipIndents := skipToContent_preserves_indents before skipped skip
  have skipMarks := L4YAML.Proofs.PendingKeysStable.skipToContent_preserves_pendingKeys before skipped skip
  have skipKey := L4YAML.Proofs.ExplicitKeyCoupling.skipToContent_preserves_explicitKeyCol before skipped skip
  have skipCurrent : skipped.currentIndent = before.currentIndent := currentIndent_of_indents_eq skipIndents
  have col : prep.col = skipped.col := by
    rw [final,closeStaleExplicitKey_col,saveSimpleKey_col]
    rcases cases with rfl | rfl
    · rfl
    · exact unwindIndents_col skipped skipped.col
  have noPop : unwindIndents skipped skipped.col = skipped :=
    L4YAML.Proofs.ColFloor.unwindIndents_id_of_le (by omega)
  have uIndents : u.indents = before.indents := by
    rcases cases with rfl | rfl
    · exact skipIndents
    · change (unwindIndents skipped skipped.col).indents = before.indents
      rw [noPop]; exact skipIndents
  have uMarks : u.pendingKeys = before.pendingKeys := by
    rcases cases with rfl | rfl
    · exact skipMarks
    · change (unwindIndents skipped skipped.col).pendingKeys = before.pendingKeys
      rw [noPop]; exact skipMarks
  have uKey : u.explicitKeyCol = before.explicitKeyCol := by
    rcases cases with rfl | rfl
    · exact skipKey
    · change (unwindIndents skipped skipped.col).explicitKeyCol = before.explicitKeyCol
      rw [noPop]; exact skipKey
  have uCol : u.col = prep.col := by
    rw [col]
    rcases cases with rfl | rfl
    · rfl
    · exact unwindIndents_col skipped skipped.col
  have uNotLe : ¬ (u.col : Int) ≤ u.explicitKeyCol := by rw [uCol,uKey]; omega
  have keep : closeStaleExplicitKey (saveSimpleKey u) = saveSimpleKey u := by
    unfold closeStaleExplicitKey
    split
    · rfl
    · split
      · simp [PendingKeys.staleGate,uNotLe]
      · rfl
  rw [final,keep]
  exact ⟨(saveSimpleKey_preserves_indents u).trans uIndents,
    (L4YAML.Proofs.PendingKeysStable.saveSimpleKey_preserves_pendingKeys u).trans uMarks⟩
/-- Full execution, rather than a caller dispatcher result, identifies
    the raw flow open. This is the existing flow-depth case partition with
    its successful dispatcher witness retained. -/
lemma flow_open_dispatch_of_next {sc s' prep : ScannerState} {c : Char}
    (hok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (hp : scanNextToken_preprocess sc = .ok (some (prep, c))) :
    scanNextToken_dispatchFlowIndicators (if prep.allowDirectives then
      {prep with allowDirectives := false,documentEverStarted := true} else prep)
      c = .ok (some s') := by
  have hfl := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc prep c hp
  have hadfl : (if prep.allowDirectives then
      { prep with allowDirectives := false, documentEverStarted := true } else prep).flowLevel = 0 := by
    rw [← h0, ← hfl]; split <;> rfl
  unfold scanNextToken at hok
  simp only [hp, bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · simp at hok
  rename_i u_dn h_dn
  cases u_dn
  split at hok
  · simp at hok
  rename_i u_fv h_fv
  cases u_fv
  generalize hstr : scanNextToken_dispatchStructural prep c = str_res at hok
  split at hok
  · simp at hok
  · split at hok
    · rename_i s_str
      have he := Except.ok.inj hok; injection he with he; subst he
      have := ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ hstr
      omega
    · split at hok
      · simp at hok
      rename_i u_chk h_chk
      cases u_chk
      split at hok
      · simp at hok
      rename_i u_bare h_bare
      cases u_bare
      split at hok
      · simp at hok
      · split at hok
        · rename_i s_flow hf
          have same : s_flow = s' := Option.some.inj (Except.ok.inj hok)
          exact same ▸ hf
        · split at hok
          · simp at hok
          · split at hok
            · rename_i s_block hb
              have he := Except.ok.inj hok; injection he with he; subst he
              have := ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hb
              omega
            · split at hok
              · simp at hok
              rename_i u_adj h_adj
              cases u_adj
              split at hok
              · simp at hok
              · rename_i s_cnt hc
                have he := Except.ok.inj hok; injection he with he; subst he
                have := ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc
                omega

/-- The initial question's matched source freezes across an actual
    full scanner opening to its right, without native array evidence. -/
lemma root_question_freeze_of_open {start : SurfPos} {before prep after : ScannerState} {c : Char}
    (produced : RootQuestionProduced start before)
    (step : scanNextToken before = .ok (some after))
    (zero : before.flowLevel = 0) (opened : 1 ≤ after.flowLevel)
    (walk : scanNextToken_preprocess before = .ok (some (prep,c)))
    (right : before.currentIndent < (prep.col : Int)) :
    ∃ question slot, L4YAML.Proofs.CouplingBridge.ScannerSurfCorr before slot ∧
      FrozenRootQuestion start question slot after := by
  have keyTop : before.explicitKeyCol ≤ before.currentIndent := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,keyAt,_⟩ := produced.1
    exact Int.le_of_eq keyAt
  have arrays := preprocess_arrays_of_right walk keyTop right
  obtain ⟨q,slot,corr,frozen⟩ := FrozenRootQuestion.of_produced produced
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have indents : active.indents = before.indents := by dsimp [active]; split <;> exact arrays.1
  have marks : active.pendingKeys = before.pendingKeys := by dsimp [active]; split <;> exact arrays.2
  exact ⟨q,slot,corr,(frozen.transport indents marks).flow_dispatch
    (flow_open_dispatch_of_next step zero opened walk)⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
