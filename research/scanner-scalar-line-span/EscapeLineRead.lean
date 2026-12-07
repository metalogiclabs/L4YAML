module
public import ScalarFoldLineRead
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge

lemma hex_digits_read {sc : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr sc sp) (hex : String) (count : Nat) :
    ∃ finish, ScannerSurfCorr (collectHexDigitsLoop sc hex count).2 finish ∧
      LineRead sp finish sc.line (collectHexDigitsLoop sc hex count).2.line := by
  induction count generalizing sc sp hex with
  | zero => unfold collectHexDigitsLoop; exact ⟨sp,corr,LineRead.refl _ _⟩
  | succ count ih =>
    unfold collectHexDigitsLoop
    split
    · rename_i c peek
      split
      · obtain ⟨middle,atMiddle,first⟩ := advance_read corr peek
        obtain ⟨finish,atEnd,rest⟩ := ih atMiddle _
        exact ⟨finish,atEnd,first.trans rest⟩
      · exact ⟨sp,corr,LineRead.refl _ _⟩
    · exact ⟨sp,corr,LineRead.refl _ _⟩

lemma hex_escape_read {sc ending : ScannerState} {sp : SurfPos} {c : Char} {count : Nat}
    (corr : ScannerSurfCorr sc sp) (ok : parseHexEscape sc count = .ok (c,ending)) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  obtain ⟨finish,atEnd,read⟩ := hex_digits_read corr "" count
  unfold parseHexEscape at ok
  dsimp only at ok
  split at ok
  · cases ok
  · split at ok
    · obtain ⟨_,rfl⟩ := ok
      exact ⟨finish,atEnd,read⟩
    · cases ok

/-- Decoded newline values are ordinary encoded input characters here.
    Every successful actual escape derives its span from real advances. -/
lemma escape_read {sc ending : ScannerState} {sp : SurfPos} {c : Char}
    (corr : ScannerSurfCorr sc sp) (ok : processEscape sc = .ok (c,ending)) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  unfold processEscape at ok
  split at ok
  · cases ok
  · rename_i code peek
    obtain ⟨middle,atMiddle,first⟩ := advance_read corr peek
    dsimp only at ok
    split at ok <;> first
      | (obtain ⟨_,rfl⟩ := ok; exact ⟨middle,atMiddle,first⟩)
      | skip
    · obtain ⟨finish,atEnd,rest⟩ := hex_escape_read atMiddle ok
      exact ⟨finish,atEnd,first.trans rest⟩
    · obtain ⟨finish,atEnd,rest⟩ := hex_escape_read atMiddle ok
      exact ⟨finish,atEnd,first.trans rest⟩
    · obtain ⟨finish,atEnd,rest⟩ := hex_escape_read atMiddle ok
      exact ⟨finish,atEnd,first.trans rest⟩
    · cases ok
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
