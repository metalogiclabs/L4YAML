module
public import WhitespaceMotion
public import L4YAML.Proofs.Scanner.CloseStaleExplicitKey
public import L4YAML.Proofs.Scanner.ScannerCorrectness
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.CursorSpan
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.SurfaceSpan

lemma unwindIndents_motion (s : ScannerState) (col : Int) : Motion s (unwindIndents s col) :=
  Motion.of_coordinates (unwindIndents_input_eq s col).symm (unwindIndents_inputEnd_eq s col).symm
    (unwindIndents_offset_eq s col).symm (unwindIndents_preserves_line s col).symm

lemma saveSimpleKey_motion (s : ScannerState) : Motion s (saveSimpleKey s) := by
  unfold saveSimpleKey
  repeat' split
  all_goals exact Motion.of_coordinates rfl rfl rfl rfl

lemma closeStaleExplicitKey_motion (s : ScannerState) : Motion s (closeStaleExplicitKey s) :=
  Motion.of_coordinates (closeStaleExplicitKey_input s).symm (closeStaleExplicitKey_inputEnd s).symm
    (closeStaleExplicitKey_offset s).symm (closeStaleExplicitKey_line s).symm

lemma preprocess_motion {s next : ScannerState} {ch : Char}
    (run : scanNextToken_preprocess s = .ok (some (next,ch))) : Motion s next := by
  unfold scanNextToken_preprocess at run
  simp only [bind,Except.bind,pure,Except.pure] at run
  split at run
  · cases run
  · rename_i ws skipped
    have initial := skipToContent_motion skipped
    split at run
    · cases run
    · split at run
      · have unwound := initial.trans (unwindIndents_motion ws ws.col)
        have updated := unwound.same_target
          (c := {unwindIndents ws ws.col with needIndentCheck := false}) rfl rfl rfl rfl
        split at run
        · cases run
        · split at run
          · cases run
          · simp only [Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at run
            obtain ⟨rfl,rfl⟩ := run
            exact (updated.trans (saveSimpleKey_motion _)).trans (closeStaleExplicitKey_motion _)
      · split at run
        · cases run
        · split at run
          · cases run
          · simp only [Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at run
            obtain ⟨rfl,rfl⟩ := run
            exact (initial.trans (saveSimpleKey_motion _)).trans (closeStaleExplicitKey_motion _)

lemma preprocess_noBreak {s next : ScannerState} {ch : Char} {a b : SurfPos}
    (run : scanNextToken_preprocess s = .ok (some (next,ch)))
    (first : ScannerSurfCorr s a) (last : ScannerSurfCorr next b)
    (line : s.line = next.line) : ¬ BreakBetween a b :=
  (preprocess_motion run).noBreak first last line

end L4YAML.Proofs.CursorSpan
end
