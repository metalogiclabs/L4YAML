module
public import MapSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.CloseStaleExplicitKey

/-- Every surviving row comes from the same actual index in the input
    stack. A metadata relation, not an additional scanner stack. -/
def RowsFrom (after before : ScannerState) : Prop :=
  ∀ (i : Nat) (row : IndentEntry), after.indents[i]? = some row → before.indents[i]? = some row

lemma RowsFrom.of_eq {before after : ScannerState} (indents : after.indents = before.indents) :
    RowsFrom after before := by intro i row found; simpa only [indents] using found

lemma RowsFrom.trans {before middle after : ScannerState}
    (later : RowsFrom after middle) (earlier : RowsFrom middle before) : RowsFrom after before :=
  fun i row found => earlier i row (later i row found)

lemma RowsFrom.pop {before after : ScannerState} (indents : after.indents = before.indents.pop) :
    RowsFrom after before := by
  intro i row found
  rw [indents,Array.getElem?_pop] at found
  split at found
  · exact found
  · cases found

lemma unwind_rows (sc : ScannerState) (column : Int) (fuel : Nat) :
    RowsFrom (unwindIndentsLoop sc column fuel) sc := by
  induction fuel generalizing sc with
  | zero => simp only [unwindIndentsLoop]; exact RowsFrom.of_eq rfl
  | succ fuel ih =>
    simp only [unwindIndentsLoop]
    split
    · exact (ih _).trans (RowsFrom.pop rfl)
    · exact RowsFrom.of_eq rfl

/-- Actual preprocessing selects only surviving original rows. It can pop
    arbitrarily many deeper rows and clear marks, without a row-survival
    hypothesis from the semantic frame's caller. -/
lemma preprocess_rows {before after : ScannerState} {c : Char}
    (step : scanNextToken_preprocess before = .ok (some (after,c))) : RowsFrom after before := by
  unfold scanNextToken_preprocess at step
  simp only [bind,pure,Pure.pure,Except.pure,Except.bind] at step
  split at step
  · contradiction
  · rename_i skipped skip
    have prior := RowsFrom.of_eq (skipToContent_preserves_indents before skipped skip)
    split at step
    · simp at step
    · split at step
      · split at step
        · contradiction
        · split at step
          · simp at step
          · simp only [Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at step
            obtain ⟨rfl,_⟩ := step
            apply RowsFrom.trans (RowsFrom.of_eq
              ((closeStaleExplicitKey_indents _).trans (saveSimpleKey_preserves_indents _)))
            exact (unwind_rows skipped skipped.col skipped.indents.size).trans prior
      · split at step
        · contradiction
        · split at step
          · simp at step
          · simp only [Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at step
            obtain ⟨rfl,_⟩ := step
            exact (RowsFrom.of_eq
              ((closeStaleExplicitKey_indents _).trans (saveSimpleKey_preserves_indents _))).trans prior

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
