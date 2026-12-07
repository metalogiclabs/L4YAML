module
public import WhitespaceMotion
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.CursorSpan
open L4YAML L4YAML.Scanner

lemma collectHexDigitsLoop_motion (s : ScannerState) (text : String) (fuel : Nat) :
    Motion s (collectHexDigitsLoop s text fuel).2 := by
  induction fuel generalizing s text with
  | zero => simpa only [collectHexDigitsLoop] using Motion.refl s
  | succ fuel ih =>
    unfold collectHexDigitsLoop
    split
    · split
      · exact (Motion.advance s).trans (ih _ _)
      · exact .refl s
    · exact .refl s

lemma parseHexEscape_motion {s next : ScannerState} {n : Nat} {ch : Char}
    (run : parseHexEscape s n = .ok (ch,next)) : Motion s next := by
  unfold parseHexEscape at run
  dsimp only [] at run
  split at run
  · cases run
  · try dsimp only [] at run
    split at run
    · simp only [Except.ok.injEq,Prod.mk.injEq] at run
      obtain ⟨rfl,rfl⟩ := run
      exact collectHexDigitsLoop_motion _ _ _
    · cases run

lemma processEscape_motion {s next : ScannerState} {ch : Char}
    (run : processEscape s = .ok (ch,next)) : Motion s next := by
  unfold processEscape at run
  split at run
  · cases run
  · dsimp only [] at run
    split at run
    all_goals first
      | exact (Motion.advance s).trans (parseHexEscape_motion run)
      | (cases run <;> exact Motion.advance s)

lemma foldQuotedNewlinesLoop_motion (s : ScannerState) (count fuel : Nat) :
    Motion s (foldQuotedNewlinesLoop s count fuel).1 := by
  induction fuel generalizing s count with
  | zero => simpa only [foldQuotedNewlinesLoop] using Motion.refl s
  | succ fuel ih =>
    unfold foldQuotedNewlinesLoop
    dsimp only []
    split
    · split
      · split
        · exact .refl s
        · exact ((skipWhitespace_motion s).trans (Motion.consumeNewline _)).trans (ih _ _)
      · exact .refl s
    · exact .refl s

lemma foldQuotedNewlines_motion {s next : ScannerState} {text : String}
    (run : foldQuotedNewlines s = .ok (text,next)) : Motion s next := by
  unfold foldQuotedNewlines at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  have initial := (((Motion.consumeNewline s).trans
    (foldQuotedNewlinesLoop_motion (consumeNewline s) 0 (s.inputEnd-(consumeNewline s).offset+1))).trans
    (skipSpaces_motion _)).trans (skipWhitespace_motion _)
  repeat' first | split at run | dsimp only [] at run
  all_goals cases run <;> exact initial

lemma collectSingleQuotedLoop_motion {s next : ScannerState} {text result : String}
    (fuel : Nat) (pos : YamlPos) (flow : Bool) (indent : Int) (ending : Nat)
    (run : collectSingleQuotedLoop s text fuel pos flow indent ending = .ok (result,next)) : Motion s next := by
  induction fuel generalizing s text with
  | zero => cases run
  | succ fuel ih =>
    unfold collectSingleQuotedLoop at run
    split at run
    · cases run
    · dsimp only [] at run
      split at run
      · exact ((Motion.advance s).trans (Motion.advance _)).trans (ih run)
      · cases run; exact Motion.advance s
    · split at run
      · simp only [bind,Except.bind] at run
        split at run
        · cases run
        · rename_i pair folded
          obtain ⟨foldText,land⟩ := pair
          have moved := foldQuotedNewlines_motion folded
          dsimp only [] at run
          split at run
          · cases run
          · split at run
            · cases run
            · exact moved.trans (ih run)
      · split at run
        · cases run
        · exact (Motion.advance s).trans (ih run)

lemma collectDoubleQuotedLoop_motion {s next : ScannerState} {text result : String}
    (fuel : Nat) (pos : YamlPos) (flow : Bool) (indent : Int) (ending prefixLength : Nat)
    (run : collectDoubleQuotedLoop s text fuel pos flow indent ending prefixLength = .ok (result,next)) : Motion s next := by
  induction fuel generalizing s text prefixLength with
  | zero => cases run
  | succ fuel ih =>
    unfold collectDoubleQuotedLoop at run
    split at run
    · cases run
    · cases run; exact Motion.advance s
    · dsimp only [] at run
      split at run
      · split at run
        · simp only [bind,Except.bind] at run
          split at run
          · cases run
          · rename_i pair folded
            obtain ⟨foldText,land⟩ := pair
            have moved := (Motion.advance s).trans (foldQuotedNewlines_motion folded)
            dsimp only [] at run
            split at run
            · cases run
            · split at run
              · cases run
              · exact moved.trans (ih _ run)
        · simp only [bind,Except.bind] at run
          split at run
          · cases run
          · rename_i pair escaped
            obtain ⟨escapedChar,land⟩ := pair
            exact ((Motion.advance s).trans (processEscape_motion escaped)).trans (ih _ run)
      · cases run
    · split at run
      · simp only [bind,Except.bind] at run
        split at run
        · cases run
        · rename_i pair folded
          obtain ⟨foldText,land⟩ := pair
          have moved := foldQuotedNewlines_motion folded
          dsimp only [] at run
          split at run
          · cases run
          · split at run
            · cases run
            · exact moved.trans (ih _ run)
      · split at run
        · cases run
        · exact (Motion.advance s).trans (ih _ run)

lemma scanSingleQuoted_motion {s next : ScannerState} (run : scanSingleQuoted s = .ok next) : Motion s next := by
  unfold scanSingleQuoted at run
  simp only [bind,Except.bind] at run
  split at run
  · cases run
  · rename_i pair collected
    obtain ⟨text,land⟩ := pair
    have initial := (Motion.advance s).trans (collectSingleQuotedLoop_motion _ _ _ _ _ collected)
    dsimp only [] at run
    repeat' first | split at run | dsimp only [] at run
    all_goals cases run <;> exact initial.same_target rfl rfl rfl rfl

lemma scanDoubleQuoted_motion {s next : ScannerState} (run : scanDoubleQuoted s = .ok next) : Motion s next := by
  unfold scanDoubleQuoted at run
  simp only [bind,Except.bind] at run
  split at run
  · cases run
  · rename_i pair collected
    obtain ⟨text,land⟩ := pair
    have initial := (Motion.advance s).trans (collectDoubleQuotedLoop_motion _ _ _ _ _ _ collected)
    dsimp only [] at run
    repeat' first | split at run | dsimp only [] at run
    all_goals cases run <;> exact initial.same_target rfl rfl rfl rfl

end L4YAML.Proofs.CursorSpan
end
