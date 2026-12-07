module
public import ScalarMotion
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.CursorSpan
open L4YAML L4YAML.Scanner

lemma skipBlankLinesLoop_motion (s : ScannerState) (count fuel ending : Nat) :
    Motion s (skipBlankLinesLoop s count fuel ending).2 := by
  induction fuel generalizing s count with
  | zero => simpa only [skipBlankLinesLoop] using Motion.refl s
  | succ fuel ih =>
    unfold skipBlankLinesLoop
    dsimp only []
    split
    · split
      · split
        · exact .refl s
        · exact ((skipWhitespace_motion s).trans (Motion.consumeNewline _)).trans (ih _ _)
      · exact .refl s
    · exact .refl s

lemma handleBlockLineBreak_motion {s next : ScannerState} {text result : String} (indent ending : Nat)
    (run : collectPlainScalar_handleBlockLineBreak s text indent ending = some (result,next)) : Motion s next := by
  unfold collectPlainScalar_handleBlockLineBreak at run
  dsimp only [] at run
  repeat' split at run
  all_goals cases run <;> exact ((((Motion.consumeNewline s).trans
    (skipBlankLinesLoop_motion _ 0 _ ending)).trans (skipSpaces_motion _)).trans (skipWhitespace_motion _))

lemma terminates_motion {s : ScannerState} {result : PlainScalarResult} (ch : Char) (text spaces : String) (flow : Bool)
    (run : collectPlainScalar_terminates? ch s text spaces flow = some result) : Motion s result.state := by
  unfold collectPlainScalar_terminates? at run
  repeat' first | split at run | dsimp only [] at run
  all_goals cases run <;> exact Motion.refl s

lemma collectPlainScalarLoop_motion {s : ScannerState} {text spaces : String} {result : PlainScalarResult}
    (fuel : Nat) (flow : Bool) (indent ending : Nat)
    (run : collectPlainScalarLoop s text spaces fuel flow indent ending = .ok result) : Motion s result.state := by
  induction fuel generalizing s text spaces with
  | zero => cases run; exact .refl s
  | succ fuel ih =>
    unfold collectPlainScalarLoop at run
    split at run
    · cases run; exact .refl s
    · rename_i ch peek
      split at run
      · rename_i stopped terminated
        cases run
        exact terminates_motion ch _ _ _ terminated
      · split at run
        · split at run
          · simp only [bind,Except.bind] at run
            split at run
            · cases run
            · rename_i pair folded
              obtain ⟨foldText,land⟩ := pair
              have moved := foldQuotedNewlines_motion folded
              dsimp only [] at run
              split at run
              · cases run; exact .refl s
              · split at run
                · cases run
                · split at run
                  · rename_i recursive recurse
                    split at run
                    · cases run; exact .refl s
                    · cases run; exact moved.trans (ih recurse)
                  · cases run
          · split at run
            · cases run; exact .refl s
            · rename_i pair continued
              obtain ⟨nextText,land⟩ := pair
              have moved := handleBlockLineBreak_motion _ _ continued
              dsimp only [] at run
              split at run
              · cases run; exact .refl s
              · split at run
                · rename_i recursive recurse
                  split at run
                  · cases run; exact .refl s
                  · cases run; exact moved.trans (ih recurse)
                · cases run
        · split at run
          · exact (Motion.advance s).trans (ih run)
          · split at run
            · cases run; exact .refl s
            · exact (Motion.advance s).trans (ih run)

lemma scanPlainScalar_motion {s next : ScannerState} (run : scanPlainScalar s = .ok next) : Motion s next := by
  unfold scanPlainScalar at run
  simp only [bind,Except.bind] at run
  split at run
  · cases run
  · rename_i result collected
    cases run
    exact (collectPlainScalarLoop_motion _ _ _ _ collected).same_target rfl rfl rfl rfl

end L4YAML.Proofs.CursorSpan
end
