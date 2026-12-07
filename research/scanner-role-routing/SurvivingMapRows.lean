import PairedMapSource
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.CloseStaleExplicitKey
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Unwinding cannot remove a real row at or below the landing column.
    This states identity at the actual index, without a second stack. -/
lemma unwind_keeps_row {sc : ScannerState} {entry : IndentEntry} {i : Nat} {column : Int}
    (found : sc.indents[i]? = some entry) (below : entry.column ≤ column) (fuel : Nat) :
    (unwindIndentsLoop sc column fuel).indents[i]? = some entry := by
  induction fuel generalizing sc with
  | zero => simpa only [unwindIndentsLoop] using found
  | succ fuel ih =>
    simp only [unwindIndentsLoop]
    split
    · rename_i condition
      have cond : sc.currentIndent > column ∧ sc.indents.size > 1 := by simpa using condition
      have inBounds := (Array.getElem?_eq_some_iff.mp found).1
      have keep : i < sc.indents.size-1 := by
        by_cases kept : i < sc.indents.size-1
        · exact kept
        exfalso
        have last : i = sc.indents.size-1 := by omega
        have value := found
        rw [Array.getElem?_eq_getElem inBounds] at value
        have current := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last (show 0 < sc.indents.size by omega)
        have atCurrent : sc.currentIndent = sc.indents[i].column := by simpa only [←last] using current
        rw [Option.some.inj value] at atCurrent
        omega
      change (unwindIndentsLoop (popStep sc) column fuel).indents[i]? = some entry
      apply ih
      rw [popStep_indents,Array.getElem?_pop,ite_eq_left keep]
      exact found
    · exact found

lemma preprocess_keeps_row {before prep : ScannerState} {ch : Char} {i : Nat} {entry : IndentEntry}
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (found : before.indents[i]? = some entry) (below : entry.column ≤ (prep.col : Int)) :
    prep.indents[i]? = some entry := by
  obtain ⟨u,skipped,skip,final,cases⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim walk
  have skipIndents := skipToContent_preserves_indents before skipped skip
  have skippedFound : skipped.indents[i]? = some entry := by rw [skipIndents]; exact found
  have col : prep.col = skipped.col := by
    rw [final,closeStaleExplicitKey_col,saveSimpleKey_col]
    rcases cases with rfl | rfl
    · rfl
    · exact unwindIndents_col skipped skipped.col
  rw [final,closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]
  rcases cases with rfl | rfl
  · exact skippedFound
  · exact unwind_keeps_row skippedFound (by omega) skipped.indents.size

/-- Both original source families survive every actual dedent which keeps
    their row at or below the landing. No after row/source is a premise. -/
lemma PairedMapSource.preprocess_survives {start first : L4YAML.Surface.SurfPos}
    {before prep : ScannerState} {old : Fin before.indents.size} {prior : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    {ch : Char} (original : PairedMapSource start first before old prior)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (below : before.indents[old].column ≤ (prep.col : Int)) :
    ∃ level : Fin prep.indents.size, level.val = old.val ∧ PairedMapSource start first prep level prior := by
  have kept := preprocess_keeps_row walk (Array.getElem?_eq_getElem old.isLt) below
  let level : Fin prep.indents.size := ⟨old.val,(Array.getElem?_eq_some_iff.mp kept).1⟩
  have row : prep.indents[level] = before.indents[old] := by
    rw [Array.getElem?_eq_getElem level.isLt] at kept
    exact Option.some.inj kept
  exact ⟨level,rfl,original.preprocess walk row⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
