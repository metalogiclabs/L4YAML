import NestedSequenceLeaf
import ActualSequenceContinue
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Reuse the independently qualified actual same-column producer AND
preserve the enclosing ORIGINAL sequence source/grammar context. -/
lemma NestedSequenceCompletedOrigins.actual_inner_dash {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState} {parent : Fin before.indents.size} {parentSlot : SurfPos}
    (current : NestedSequenceCompletedOrigins start prior before parent parentSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '-' = .ok (some after))
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line)
    (sameColumn : before.currentIndent = (prep.col : Int)) :
    ∃ returned : Fin after.indents.size, returned.val = parent.val ∧ NestedSequenceOrigins start prior after returned parentSlot := by
  have produced := current.inner.actual_sequence_continue bundle walk block dispatch next nic real later sameColumn
  obtain ⟨child,oldSlot,gram,scan,top,lower,original,retained,context,_,_,corr,whites,itemS,itemT⟩ := current.origin
  obtain ⟨slot,level,levelTop,slotColumn,_,_,atSlot⟩ := produced.origin
  obtain ⟨dash,prepared⟩ := scanNextToken_preprocess_corr before scan corr prep '-' walk
  obtain ⟨line,comments,_,indent⟩ := actual_sequence_continuation_layout corr whites next nic real later walk prepared block dispatch
  have prepRows := preprocess_indents_at_or_right walk (Int.le_of_eq sameColumn)
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have activeCurrent : active.currentIndent = (active.col:Int) := by
    rw [currentIndent_of_indents_eq (activeRows.trans prepRows),activeCol]; exact sameColumn
  have raw : scanBlockEntry active = .ok after := (dispatchBlockIndicators_dash_scan dispatch).2
  have rows : after.indents = before.indents := by
    rw [scanBlockEntry_indents activeBlock raw]
    unfold pushSequenceIndent
    rw [ite_eq_right (by omega)]
    exact activeRows.trans prepRows
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by dsimp [active]; split <;> exact sound.slots
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have activeMark := (L4YAML.Proofs.RegisterWitness.scanBlockEntry_markedCols activeBlock raw
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active) activeSlots).mem member
    have prepMark : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using activeMark
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem prepMark
  let returned : Fin after.indents.size := ⟨parent.val,by rw [rows]; exact parent.isLt⟩
  have parentRow : after.indents[returned] = before.indents[parent] := by simp only [rows]; rfl
  have childIndex : level.val = child.val := by
    have size := congrArg Array.size rows
    omega
  have childRow : after.indents[level] = before.indents[child] := by
    have found : after.indents[level.val]? = some before.indents[child] := by rw [childIndex,rows]; exact Array.getElem?_eq_getElem child.isLt
    rw [Array.getElem?_eq_getElem level.isLt] at found
    exact Option.some.inj found
  have widths : width after level = width before child := by simp only [width,childRow]
  have currentRow : before.currentIndent = before.indents[child].column := by
    change before.currentIndent = before.indents[child.val].column
    simpa only [top] using L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
  have nonnegative : 0 ≤ before.indents[child].column := by rw [← currentRow,sameColumn]; omega
  have atColumn : width after level = prep.col := by unfold width; rw [childRow,← currentRow,sameColumn]; simp
  have activeCorr : ScannerSurfCorr active dash := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some '-' := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  obtain ⟨actualSlot,token,safe,actualCorr⟩ := dispatchBlockEntry_full_prod active dash activeCorr peek dispatch
  have slotEq : actualSlot = slot := ScannerSurfCorr_unique actualCorr atSlot
  subst actualSlot
  have indentation : SIndent (width after level) line dash := by simpa only [atColumn,prepared.col_eq] using indent
  have completedS : SBlockIndented (width after level) .blockIn oldSlot line := widths.symm ▸ itemS line comments
  have completedT : TBlockIndented (width after level) .blockIn oldSlot line [] := widths.symm ▸ itemT line comments
  have movedContext := (context.reindex parentRow childRow).following_dash completedS completedT indentation token safe
  have nextContext : SequenceItemContext after returned level parentSlot slot [] := by
    simpa only [List.nil_append] using movedContext
  exact ⟨returned,rfl,produced,level,slot,levelTop,by change parent.val < level.val; omega,atSlot,
    original.reindex parentRow (fun c member _ => cover c member),
    retained.reindex parentRow (fun c member _ => cover c member),nextContext⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
