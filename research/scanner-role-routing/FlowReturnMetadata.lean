import RuntimeLineReadBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.PreprocessProduction L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCoupling
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
/-- Every actual flow-depth change comes from the actual flow dispatcher.
    This exposes one execution witness for all close-side metadata. -/
lemma flow_dispatch_of_depth_change {sc s' prep : ScannerState} {c : Char}
    (hok : scanNextToken sc = .ok (some s'))
    (changed : sc.flowLevel ≠ s'.flowLevel)
    (hp : scanNextToken_preprocess sc = .ok (some (prep,c))) :
    scanNextToken_dispatchFlowIndicators (if prep.allowDirectives then
      {prep with allowDirectives := false,documentEverStarted := true} else prep)
      c = .ok (some s') := by
  have hfl := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc prep c hp
  have hadfl : (if prep.allowDirectives then
      { prep with allowDirectives := false, documentEverStarted := true } else prep).flowLevel = sc.flowLevel := by
    rw [← hfl]; split <;> rfl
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

lemma flow_dispatch_close_shape {before after : ScannerState} {ch : Char}
    (positive : 0 < before.flowLevel) (zero : after.flowLevel = 0)
    (run : scanNextToken_dispatchFlowIndicators before ch = .ok (some after)) :
    (ch = ']' ∧ after = scanFlowSequenceEnd before) ∨
      (ch = '}' ∧ after = scanFlowMappingEnd before) := by
  unfold scanNextToken_dispatchFlowIndicators at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  repeat' first | split at run | dsimp only [] at run
  all_goals first
    | (cases run <;> exact Or.inl ⟨by simpa using (show (ch == ']') = true by assumption),rfl⟩)
    | (cases run <;> exact Or.inr ⟨by simpa using (show (ch == '}') = true by assumption),rfl⟩)
    | (cases run <;> simp [scanFlowSequenceStart,
        L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel,
        L4YAML.Proofs.ScannerCorrectness.emit_preserves_flowLevel] at zero)
    | (cases run <;> simp [scanFlowMappingStart,
        L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel,
        L4YAML.Proofs.ScannerCorrectness.emit_preserves_flowLevel] at zero)
    | (cases run <;> (have hf := L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel before _ (by assumption); omega))

lemma flow_exit_flags {before after prep : ScannerState} {ch : Char}
    (step : scanNextToken before = .ok (some after)) (positive : 0 < before.flowLevel)
    (zero : after.flowLevel = 0)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch))) :
    after.needIndentCheck = false ∧ after.simpleKeyAllowed = false ∧ CompletedTail after := by
  have raw := flow_dispatch_of_depth_change step (by omega) walk
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have flowPrep := preprocess_preserves_flowLevel before prep ch walk
  have activePositive : 0 < active.flowLevel := by dsimp [active]; split <;> exact flowPrep ▸ positive
  rcases flow_dispatch_close_shape activePositive zero raw with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact ⟨rfl,rfl,(staleNodeTail_scanFlowSequenceEnd active).toCompletedTail⟩
  · exact ⟨rfl,rfl,(staleNodeTail_scanFlowMappingEnd active).toCompletedTail⟩

lemma next_preprocessed {before after : ScannerState}
    (step : scanNextToken before = .ok (some after)) :
    ∃ prep ch, scanNextToken_preprocess before = .ok (some (prep,ch)) := by
  cases walk : scanNextToken_preprocess before with
  | error e => simp [scanNextToken,walk,bind,Except.bind] at step
  | ok value => cases value with
    | none => simp [scanNextToken,walk,bind,Except.bind,pure,Except.pure] at step
    | some pair => exact ⟨pair.1,pair.2,rfl⟩

lemma flow_exit_comment_gate {before after prep : ScannerState} {ch : Char} {position : L4YAML.Surface.SurfPos}
    (corr : L4YAML.Proofs.CouplingBridge.ScannerSurfCorr before position)
    (step : scanNextToken before = .ok (some after)) (positive : 0 < before.flowLevel)
    (zero : after.flowLevel = 0)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch))) : ¬ CommentOk after := by
  obtain ⟨atPrep,prepCorr⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr
    before position corr prep ch walk
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeCorr : L4YAML.Proofs.CouplingBridge.ScannerSurfCorr active atPrep :=
    corr_of_allowDirectives_update prepCorr
  have originalPeek : prep.peek? = some ch := preprocess_some_peek walk
  have peek : active.peek? = some ch := by dsimp [active]; split <;> exact originalPeek
  have flowPrep := preprocess_preserves_flowLevel before prep ch walk
  have activePositive : 0 < active.flowLevel := by dsimp [active]; split <;> exact flowPrep ▸ positive
  have raw := flow_dispatch_of_depth_change step (by omega) walk
  rcases flow_dispatch_close_shape activePositive zero raw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨p,token,atP⟩ := L4YAML.Proofs.StructureProduction.scanFlowSequenceEnd_prod
      active atPrep activeCorr peek
    have col : (scanFlowSequenceEnd active).col ≠ 0 := by have hc := atP.col_eq; have ht := glit_col token; omega
    exact L4YAML.Proofs.PreprocessProduction.CommentOk_false_of_peekBack col
      (scanFlowSequenceEnd_peekBack activeCorr peek) (by decide)
  · obtain ⟨p,token,atP⟩ := L4YAML.Proofs.StructureProduction.scanFlowMappingEnd_prod
      active atPrep activeCorr peek
    have col : (scanFlowMappingEnd active).col ≠ 0 := by have hc := atP.col_eq; have ht := glit_col token; omega
    exact L4YAML.Proofs.PreprocessProduction.CommentOk_false_of_peekBack col
      (scanFlowMappingEnd_peekBack activeCorr peek) (by decide)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
