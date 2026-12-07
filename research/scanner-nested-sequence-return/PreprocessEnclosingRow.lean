import SequenceContinueLayout
import PreprocessRows
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.CloseStaleExplicitKey
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- A real unwind cannot pop an original row at or left of its landing.
This is the survival direction missing from RowsFrom; no semantic source. -/
lemma unwind_original_row {sc : ScannerState} {column : Int} {i : Nat} {row : IndentEntry}
    (found : sc.indents[i]? = some row) (lower : row.column ≤ column) (fuel : Nat) :
    (unwindIndentsLoop sc column fuel).indents[i]? = some row := by
  induction fuel generalizing sc with
  | zero => simpa only [unwindIndentsLoop] using found
  | succ fuel ih =>
    simp only [unwindIndentsLoop]
    split
    · rename_i go
      have gt : sc.currentIndent > column := by simpa using (Bool.and_eq_true_iff.mp go).1
      have size : 1 < sc.indents.size := by simpa using (Bool.and_eq_true_iff.mp go).2
      have bound := (Array.getElem?_eq_some_iff.mp found).1
      have item : sc.indents[i] = row := by
        rw [Array.getElem?_eq_getElem bound] at found
        exact Option.some.inj found
      have top := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last (by omega : 0 < sc.indents.size)
      have kept : i < sc.indents.size-1 := by
        by_cases fits : i < sc.indents.size-1
        · exact fits
        · have equal : i = sc.indents.size-1 := by omega
          have last : (sc.indents[sc.indents.size-1]'(by omega)).column = row.column := by
            simpa only [equal] using congrArg IndentEntry.column item
          omega
      apply ih
      simpa only [ScannerState.emit,Array.getElem?_pop,kept,ite_true] using found
    · exact found

lemma preprocess_original_row {before prep : ScannerState} {ch : Char} {i : Nat} {row : IndentEntry}
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (found : before.indents[i]? = some row) (lower : row.column ≤ (prep.col:Int)) :
    prep.indents[i]? = some row := by
  unfold scanNextToken_preprocess at walk
  simp only [bind,pure,Pure.pure,Except.pure,Except.bind] at walk
  split at walk
  · contradiction
  · rename_i skipped skip
    have prior := skipToContent_preserves_indents before skipped skip
    have old : skipped.indents[i]? = some row := by simpa only [prior] using found
    split at walk
    · simp at walk
    · split at walk
      · split at walk
        · contradiction
        · split at walk
          · simp at walk
          · simp only [Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at walk
            obtain ⟨rfl,_⟩ := walk
            simp only [closeStaleExplicitKey_col,saveSimpleKey_col,unwindIndents_col] at lower
            rw [closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]
            exact unwind_original_row old lower _
      · split at walk
        · contradiction
        · split at walk
          · simp at walk
          · simp only [Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at walk
            obtain ⟨rfl,_⟩ := walk
            rw [closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]
            exact old

lemma original_row_top {sc : ScannerState} {level : Fin sc.indents.size}
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (column : sc.indents[level].column = sc.currentIndent) :
    level.val = sc.indents.size-1 := by
  have size : 0 < sc.indents.size := by have := level.isLt; omega
  have top := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last size
  change (sc.indents[level.val]'level.isLt).column = sc.currentIndent at column
  rw [top] at column
  by_cases same : level.val = sc.indents.size-1
  · exact same
  · have next : level.val+1 < sc.indents.size := by have := level.isLt; omega
    have strict := mono level.val next
    have upper := mono.le_last (sc.indents.size-1) (by omega) (level.val+1) next (by omega)
    omega

/-- A real later-line landing onto an existing original enclosing row
PRODUCES that surviving row at the current top. No after row/top premise. -/
lemma preprocess_original_top {before prep : ScannerState} {ch : Char}
    {gram scan : SurfPos} (old : Fin before.indents.size)
    (bundle : ScanBundle before) (corr : ScannerSurfCorr before scan)
    (whites : GStar SSWhite gram scan) (next : NextIsSep before)
    (nic : before.needIndentCheck = false)
    (real : L4YAML.Proofs.FlowAdjacency.LastTokenReal before.tokens)
    (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (block : prep.inFlow = false) (column : before.indents[old].column = (prep.col:Int)) :
    ∃ level : Fin prep.indents.size, level.val = old.val ∧
      prep.indents[level] = before.indents[old] ∧ level.val = prep.indents.size-1 := by
  have found := preprocess_original_row walk (Array.getElem?_eq_getElem old.isLt) (Int.le_of_eq column)
  let level : Fin prep.indents.size := ⟨old.val,(Array.getElem?_eq_some_iff.mp found).1⟩
  have row : prep.indents[level] = before.indents[old] := by
    rw [Array.getElem?_eq_getElem level.isLt] at found
    exact Option.some.inj found
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono walk bundle.mono
  have base := L4YAML.Proofs.IndentStackBase.preprocess_base walk bundle.base
  have lower := mono.le_currentIndent prep.indents[level] (Array.mem_iff_getElem.mpr ⟨level.val,level.isLt,rfl⟩)
  rw [row,column] at lower
  obtain ⟨_,_,_,split,_,_,_,_,_⟩ := preprocess_some_ssl_comments_landing before scan prep ch corr walk whites (fun _ _ => next.gate)
  have upper : prep.currentIndent ≤ (prep.col:Int) := by
    rcases split with landed | inline
    · rcases (landed.2.2 (by rw [corr.col_eq]; exact nonzero) block).2.2.2 with floor | tiny
      · exact floor
      · have negative := base.currentIndent_of_size_le_one tiny
        omega
    · have equal := (inline.2.2.1 nic real).1
      omega
  have top := original_row_top mono (by rw [row,column]; omega)
  exact ⟨level,rfl,row,top⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
