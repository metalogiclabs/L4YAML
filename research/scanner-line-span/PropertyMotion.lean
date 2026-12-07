module
public import WhitespaceMotion
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.CursorSpan
open L4YAML L4YAML.Scanner

lemma collectAnchorNameLoop_motion (s : ScannerState) (text : String) (fuel : Nat) :
    Motion s (collectAnchorNameLoop s text fuel).2 := by
  induction fuel generalizing s text with
  | zero => simpa only [collectAnchorNameLoop] using Motion.refl s
  | succ fuel ih =>
    unfold collectAnchorNameLoop
    split
    · split
      · exact (Motion.advance s).trans (ih _ _)
      · exact .refl s
    · exact .refl s

lemma scanAnchorOrAlias_motion {s next : ScannerState} (anchor : Bool)
    (run : scanAnchorOrAlias s anchor = .ok next) : Motion s next := by
  unfold scanAnchorOrAlias at run
  dsimp only [] at run
  split at run
  · cases run
  · cases run
    exact ((Motion.advance s).trans (collectAnchorNameLoop_motion _ "" _)).same_target rfl rfl rfl rfl

lemma collectVerbatimTagLoop_motion (s : ScannerState) (text : String) (fuel : Nat) :
    Motion s (collectVerbatimTagLoop s text fuel).2.2 := by
  induction fuel generalizing s text with
  | zero => simpa only [collectVerbatimTagLoop] using Motion.refl s
  | succ fuel ih =>
    unfold collectVerbatimTagLoop
    split
    · exact Motion.advance s
    · split
      · exact (Motion.advance s).trans (ih _ _)
      · exact .refl s
    · exact .refl s

lemma collectTagSuffixLoop_motion (s : ScannerState) (text : String) (fuel : Nat) :
    Motion s (collectTagSuffixLoop s text fuel).2 := by
  induction fuel generalizing s text with
  | zero => simpa only [collectTagSuffixLoop] using Motion.refl s
  | succ fuel ih =>
    unfold collectTagSuffixLoop
    split
    · split
      · exact (Motion.advance s).trans (ih _ _)
      · exact .refl s
    · exact .refl s

lemma collectTagHandleLoop_motion (s : ScannerState) (text : String) (fuel : Nat) :
    Motion s (collectTagHandleLoop s text fuel).2.2 := by
  induction fuel generalizing s text with
  | zero => simpa only [collectTagHandleLoop] using Motion.refl s
  | succ fuel ih =>
    unfold collectTagHandleLoop
    split
    · exact Motion.advance s
    · split
      · exact (Motion.advance s).trans (ih _ _)
      · exact .refl s
    · exact .refl s

lemma scanVerbatimTag_motion {s next : ScannerState} (pos : YamlPos)
    (run : scanVerbatimTag s pos = .ok next) : Motion s next := by
  unfold scanVerbatimTag at run
  dsimp only [] at run
  repeat' split at run
  all_goals cases run <;> exact ((Motion.advance s).trans
    (collectVerbatimTagLoop_motion _ "" _)).same_target rfl rfl rfl rfl

lemma scanSecondaryTag_motion (s : ScannerState) (pos : YamlPos) : Motion s (scanSecondaryTag s pos) := by
  unfold scanSecondaryTag
  dsimp only []
  exact ((Motion.advance s).trans (collectTagSuffixLoop_motion _ "" _)).same_target rfl rfl rfl rfl

lemma scanNamedTag_motion (s : ScannerState) (pos : YamlPos) (ending : Nat) : Motion s (scanNamedTag s pos ending) := by
  unfold scanNamedTag
  dsimp only []
  exact ((collectTagHandleLoop_motion s "" _).trans
    (collectTagSuffixLoop_motion _ _ _)).same_target rfl rfl rfl rfl

lemma scanTag_motion {s next : ScannerState} (run : scanTag s = .ok next) : Motion s next := by
  unfold scanTag at run
  dsimp only [] at run
  split at run
  · simp only [bind,Except.bind,pure,Except.pure] at run
    split at run
    · cases run
    · rename_i inner tagged
      cases run
      exact ((Motion.advance s).trans (scanVerbatimTag_motion _ tagged)).same_target rfl rfl rfl rfl
  · cases run
    exact ((Motion.advance s).trans (scanSecondaryTag_motion s.advance s.currentPos)).same_target rfl rfl rfl rfl
  · cases run
    exact ((Motion.advance s).trans (scanNamedTag_motion s.advance s.currentPos s.inputEnd)).same_target rfl rfl rfl rfl

end L4YAML.Proofs.CursorSpan
end
