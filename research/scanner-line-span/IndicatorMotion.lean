module
public import PreprocessMotion
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.CursorSpan
open L4YAML L4YAML.Scanner

lemma emit_motion (s : ScannerState) (token : YamlToken) : Motion s (s.emit token) :=
  Motion.of_coordinates rfl rfl rfl rfl

lemma pushMappingIndent_motion (s : ScannerState) (col : Int) : Motion s (pushMappingIndent s col) := by
  unfold pushMappingIndent
  split <;> exact Motion.of_coordinates rfl rfl rfl rfl

lemma scanValueClearKey_motion (s : ScannerState) : Motion s (scanValueClearKey s) := by
  unfold scanValueClearKey
  repeat' split
  all_goals exact Motion.of_coordinates rfl rfl rfl rfl

lemma scanValuePrepare_motion (s : ScannerState) : Motion s (scanValuePrepare s) := by
  unfold scanValuePrepare
  repeat' split
  all_goals first | exact pushMappingIndent_motion _ _ | exact Motion.of_coordinates rfl rfl rfl rfl

lemma scanFlowSequenceStart_motion (s : ScannerState) : Motion s (scanFlowSequenceStart s) := by
  unfold scanFlowSequenceStart
  dsimp only []
  let before := ({s with simpleKey := {possible := false}} : ScannerState).emit .flowSequenceStart
  have first : Motion s before := Motion.of_coordinates rfl rfl rfl rfl
  exact (first.trans (Motion.advance before)).same_target rfl rfl rfl rfl

lemma scanFlowMappingStart_motion (s : ScannerState) : Motion s (scanFlowMappingStart s) := by
  unfold scanFlowMappingStart
  dsimp only []
  let before := ({s with simpleKey := {possible := false}} : ScannerState).emit .flowMappingStart
  have first : Motion s before := Motion.of_coordinates rfl rfl rfl rfl
  exact (first.trans (Motion.advance before)).same_target rfl rfl rfl rfl

lemma scanFlowSequenceEnd_motion (s : ScannerState) : Motion s (scanFlowSequenceEnd s) := by
  unfold scanFlowSequenceEnd
  dsimp only []
  exact ((emit_motion s .flowSequenceEnd).trans (Motion.advance _)).same_target rfl rfl rfl rfl

lemma scanFlowMappingEnd_motion (s : ScannerState) : Motion s (scanFlowMappingEnd s) := by
  unfold scanFlowMappingEnd
  dsimp only []
  exact ((emit_motion s .flowMappingEnd).trans (Motion.advance _)).same_target rfl rfl rfl rfl

lemma scanFlowEntry_motion {s next : ScannerState} (run : scanFlowEntry s = .ok next) : Motion s next := by
  unfold scanFlowEntry at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  repeat' first | split at run | dsimp only [] at run
  all_goals cases run <;> exact ((emit_motion s .flowEntry).trans (Motion.advance _)).same_target rfl rfl rfl rfl

lemma scanKey_motion {s next : ScannerState} (run : scanKey s = .ok next) : Motion s next := by
  unfold scanKey at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  repeat' first | split at run | dsimp only [] at run
  all_goals cases run <;> first
    | exact (((pushMappingIndent_motion s s.col).trans (emit_motion _ .key)).trans
        (Motion.advance _)).same_target rfl rfl rfl rfl
    | exact ((emit_motion s .key).trans (Motion.advance _)).same_target rfl rfl rfl rfl

lemma scanValue_motion {s next : ScannerState} (run : scanValue s = .ok next) : Motion s next := by
  unfold scanValue at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  have first := (((scanValueClearKey_motion s).trans (scanValuePrepare_motion _)).trans
    (emit_motion _ .value)).trans (Motion.advance _)
  repeat' first | split at run | dsimp only [] at run
  all_goals cases run <;> exact first.same_target rfl rfl rfl rfl

lemma dispatchFlow_motion {s next : ScannerState} {ch : Char}
    (run : scanNextToken_dispatchFlowIndicators s ch = .ok (some next)) : Motion s next := by
  unfold scanNextToken_dispatchFlowIndicators at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  repeat' first | split at run | dsimp only [] at run
  all_goals first
    | (cases run <;> exact scanFlowSequenceStart_motion s)
    | (cases run <;> exact scanFlowSequenceEnd_motion s)
    | (cases run <;> exact scanFlowMappingStart_motion s)
    | (cases run <;> exact scanFlowMappingEnd_motion s)
    | (simp only [Except.ok.injEq,Option.some.injEq] at run; subst next; apply scanFlowEntry_motion; assumption)

end L4YAML.Proofs.CursorSpan
end
