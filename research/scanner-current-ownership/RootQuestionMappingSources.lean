module
public import QuestionMappingSources
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum

/-- Bootstrap the first bare-root mapping from the real empty stack and
    source prefix/indentation. There is no nonnegative parent source yet.
    These are actual root-phase fields and syntax, not an output-frame
    premise. Directive/explicit-document roots require their own routes. -/
lemma root_question_sources {start land question : SurfPos} {before after : ScannerState}
    {child : Fin after.indents.size}
    (indents : before.indents = #[{column := -1,isSequence := false}])
    (marks : before.pendingKeys = #[none])
    (corr : ScannerSurfCorr before question) (peek : before.peek? = some '?')
    (block : before.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (zero : land.col = 0) (hprefix : GStar SLDocumentPrefix start land)
    (indent : SIndent before.col land question) (childIndex : child.val = 1) :
    MappingSources start after ∧
      ∃ slot, GLit '?' question slot ∧ ScannerSurfCorr after slot ∧
        MapSource start question after child ∧ ParentSlot start slot after child := by
  have base : L4YAML.Proofs.IndentStackBase.SentinelBase before := by
    simp [L4YAML.Proofs.IndentStackBase.SentinelBase,indents]
  have mono : L4YAML.Proofs.IndentStackMono.Mono before := by
    simp [L4YAML.Proofs.IndentStackMono.Mono,L4YAML.Proofs.IndentStackMono.MonoArr,indents]
  have slots : L4YAML.Proofs.PendingKeySound.SlotsOk before := by
    refine ⟨by rw [marks,indents]; rfl,?_⟩
    intro i l marked
    rw [marks] at marked
    cases i <;> simp at marked
  have current : before.currentIndent = -1 := by simp [ScannerState.currentIndent,indents]
  have push : before.currentIndent < (before.col : Int) := by omega
  have step := dispatchBlock_question_scanKey dispatch
  have size := scanKey_push_size block step push
  have beforeSize : before.indents.size = 1 := by rw [indents]; rfl
  have actualRow : after.indents[child] = {column := (before.col : Int),isSequence := false} := by
    have found : after.indents[child.val]? = some {column := (before.col : Int),isSequence := false} := by
      rw [childIndex,L4YAML.Proofs.PreprocessIndentStable.scanKey_indents block step]
      unfold pushMappingIndent
      simp [push,ScannerState.emit,indents]
    rw [Array.getElem?_eq_getElem child.isLt] at found
    exact Option.some.inj found
  have widths : width after child = before.col := by simp only [width,actualRow,Int.toNat_natCast]
  have noMarks : L4YAML.Proofs.RegisterWitness.markedCols before = [] := by
    simp [L4YAML.Proofs.RegisterWitness.markedCols,marks]
  have cover := L4YAML.Proofs.RegisterWitness.scanKey_markedCols block step slots base (Int.le_of_lt push)
    (L4YAML.Proofs.RegisterWitness.MarkedColsIn.of_markedCols_nil noMarks)
  have source : MapSource start question after child :=
    .root (by rw [actualRow]; simp)
      (by intro c mark below; have member := cover.mem mark; simp only [Int.toNat_natCast,List.mem_singleton] at member; rw [widths] at below; omega)
      zero hprefix (by simpa only [widths] using indent)
  have emptyFamily : MappingSources start before := by
    intro level nonnegative _
    have bound : level.val < 1 := Nat.lt_of_lt_of_le level.isLt (Nat.le_of_eq beforeSize)
    have index : level.val = 0 := by omega
    have column : before.indents[level].column = -1 := by simp [indents,index]
    omega
  have family : MappingSources start after := by
    intro level nonnegative mapping
    by_cases old : level.val < before.indents.size
    · exact emptyFamily.scanKey_old block step slots base mono (Int.le_of_lt push) level old nonnegative mapping
    · have equal : level = child := Fin.ext (by have bound := level.isLt; omega)
      subst level
      exact ⟨question,source⟩
  obtain ⟨slot,token,afterCorr⟩ := dispatchBlockKey_full_prod _ question corr peek dispatch
  exact ⟨family,slot,token,afterCorr,source,source.question (by rw [actualRow]) (.nil _) token⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
