module
public import CursorSpan
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.CursorSpan
open L4YAML L4YAML.Scanner

lemma skipSpacesLoop_motion (s : ScannerState) (fuel : Nat) : Motion s (skipSpacesLoop s fuel) := by
  induction fuel generalizing s with
  | zero => simpa only [skipSpacesLoop] using Motion.refl s
  | succ fuel ih =>
    unfold skipSpacesLoop
    split
    · exact (Motion.advance s).trans (ih _)
    · exact .refl s

lemma skipSpaces_motion (s : ScannerState) : Motion s (skipSpaces s) := skipSpacesLoop_motion s _

lemma skipWhitespaceLoop_motion (s : ScannerState) (fuel : Nat) : Motion s (skipWhitespaceLoop s fuel) := by
  induction fuel generalizing s with
  | zero => simpa only [skipWhitespaceLoop] using Motion.refl s
  | succ fuel ih =>
    unfold skipWhitespaceLoop
    split
    · split
      · exact (Motion.advance s).trans (ih _)
      · exact .refl s
    · exact .refl s

lemma skipWhitespace_motion (s : ScannerState) : Motion s (skipWhitespace s) := skipWhitespaceLoop_motion s _

lemma skipToEndOfLineLoop_motion (s : ScannerState) (fuel : Nat) : Motion s (skipToEndOfLineLoop s fuel) := by
  induction fuel generalizing s with
  | zero => simpa only [skipToEndOfLineLoop] using Motion.refl s
  | succ fuel ih =>
    unfold skipToEndOfLineLoop
    split
    · split
      · exact .refl s
      · exact (Motion.advance s).trans (ih _)
    · exact .refl s

lemma skipToEndOfLine_motion (s : ScannerState) : Motion s (skipToEndOfLine s) := skipToEndOfLineLoop_motion s _

lemma collectCommentTextLoop_motion (s : ScannerState) (text : String) (fuel : Nat) :
    Motion s (collectCommentTextLoop s text fuel).2 := by
  induction fuel generalizing s text with
  | zero => simpa only [collectCommentTextLoop] using Motion.refl s
  | succ fuel ih =>
    unfold collectCommentTextLoop
    split
    · split
      · exact .refl s
      · exact (Motion.advance s).trans (ih _ _)
    · exact .refl s

lemma skipToContentComment_motion (s : ScannerState) : Motion s (skipToContentComment s) := by
  unfold skipToContentComment
  repeat' first | split | dsimp only []
  all_goals first
    | exact Motion.refl s
    | exact ((Motion.advance s).trans
        (collectCommentTextLoop_motion s.advance "" (s.advance.inputEnd-s.advance.offset))).same_target rfl rfl rfl rfl

lemma skipToContentWs_motion {s next : ScannerState} (run : skipToContentWs s = .ok next) : Motion s next := by
  unfold skipToContentWs at run
  split at run
  · dsimp only [] at run
    have spaces := skipSpaces_motion s
    have whites := spaces.trans (skipWhitespace_motion _)
    repeat' split at run
    all_goals cases run <;> first | exact spaces | exact whites
  · cases run
    exact skipWhitespace_motion s

lemma skipToContentLoop_motion {s next : ScannerState} (fuel : Nat)
    (run : skipToContentLoop s fuel = .ok next) : Motion s next := by
  induction fuel generalizing s with
  | zero => simp only [skipToContentLoop,Except.ok.injEq] at run; subst next; exact .refl s
  | succ fuel ih =>
    unfold skipToContentLoop at run
    split at run
    · cases run
    · rename_i first ws
      have initial := (skipToContentWs_motion ws).trans (skipToContentComment_motion first)
      dsimp only [] at run
      split at run
      · split at run
        · try dsimp only [] at run
          have newline := initial.trans (Motion.consumeNewline _)
          split at run
          · exact (newline.same_target (c := {consumeNewline (skipToContentComment first) with simpleKeyAllowed := true})
              rfl rfl rfl rfl).trans (ih run)
          · exact newline.trans (ih run)
        · cases run; exact initial
      · cases run; exact initial

lemma skipToContent_motion {s next : ScannerState} (run : skipToContent s = .ok next) : Motion s next :=
  skipToContentLoop_motion _ run

end L4YAML.Proofs.CursorSpan
end
