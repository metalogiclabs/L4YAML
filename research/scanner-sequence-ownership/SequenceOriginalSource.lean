module
public import PrefixedQuestionSource
public import FlowSurfaceProjection
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.RegisterWitness
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.NodeProduction
open L4YAML.Proofs.PreprocessIndentStable

lemma marked_le_top_row {sc : ScannerState} {level : Fin sc.indents.size}
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (top : level.val = sc.indents.size-1) :
    ∀ column ∈ markedCols sc, column ≤ width sc level := by
  intro column marked
  obtain ⟨old,atColumn⟩ := marked_row marked
  have ordered := mono.le_last level.val level.isLt old.val old.isLt
    (by have := old.isLt; omega)
  rw [← atColumn]
  exact Int.toNat_le_toNat ordered

/-- The actual compact dash produces a sequence slot from the original
    question slot. The original map mark is retained by the real dispatch;
    the new sequence row contributes no invented mapping owner. -/
lemma ParentSlot.compact_dash_source {start parentSlot dash : SurfPos} {before after : ScannerState}
    {parent : Fin before.indents.size} {child : Fin after.indents.size} {offset : Nat}
    (original : ParentSlot start parentSlot before parent)
    (mapping : before.indents[parent].isSequence = false)
    (top : parent.val = before.indents.size-1)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (corr : ScannerSurfCorr before dash) (peek : before.peek? = some '-')
    (step : scanNextToken_dispatchBlockIndicators before '-' = .ok (some after))
    (indent : SIndent offset parentSlot dash)
    (nonnegative : 0 ≤ after.indents[child].column)
    (columns : width after child = width before parent+1+offset) :
    ∃ slot, GLit '-' dash slot ∧ ScannerSurfCorr after slot ∧ SeqSlot start slot after child := by
  obtain ⟨noFlow,raw⟩ := dispatchBlockIndicators_dash_scan step
  have cover := scanBlockEntry_markedCols noFlow raw (MarkedColsIn.self before) slots
  have below := marked_le_top_row mono top
  obtain ⟨slot,token,safe,atSlot⟩ := dispatchBlockEntry_full_prod before dash corr peek step
  have embed : ∀ e, SeqFill after child slot e → Fill before parent parentSlot e := by
    intro e filled
    obtain ⟨v,item,tail⟩ := filled
    have seq : SCompactSeq (width after child) dash e := .mk _ _ _ _ _ token safe item tail
    simpa only [Fill,mapping,Bool.false_eq_true,↓reduceIte] using
      (SBlockIndented.compactSeq (width before parent) .blockOut offset parentSlot dash e
        indent (columns ▸ seq))
  refine ⟨slot,token,atSlot,nonnegative,fun e filled => original.complete e (embed e filled),?_,?_⟩
  · intro e filled column marked _
    have old := cover.mem marked
    exact original.resume e (embed e filled) column old (below column old)
  · intro gram future survives filled column marked _
    have old := cover.mem marked
    exact original.retain gram future
      (fun c member bound => cover.mem (survives c member (by rw [columns]; omega)))
      (fun e comments => embed e (filled e comments)) column old (below column old)

/-- A compact dash derives its actual newly pushed row and width from
    execution and the original question slot's column. There is no selected
    after-row/source/owner premise. -/
lemma ParentSlot.compact_dash {start parentSlot dash : SurfPos} {before after : ScannerState}
    {parent : Fin before.indents.size} {offset : Nat}
    (original : ParentSlot start parentSlot before parent)
    (mapping : before.indents[parent].isSequence = false)
    (top : parent.val = before.indents.size-1)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (corr : ScannerSurfCorr before dash) (peek : before.peek? = some '-')
    (step : scanNextToken_dispatchBlockIndicators before '-' = .ok (some after))
    (slotColumn : parentSlot.col = width before parent+1)
    (indent : SIndent offset parentSlot dash) :
    ∃ (child : Fin after.indents.size) (slot : SurfPos),
      child.val = before.indents.size ∧
      after.indents[child] = {column := (before.col : Int),isSequence := true} ∧
      GLit '-' dash slot ∧ ScannerSurfCorr after slot ∧ SeqSlot start slot after child := by
  have positive : 0 < before.indents.size := by have := parent.isLt; omega
  have current := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last positive
  have currentRow : before.currentIndent = before.indents[parent].column := by
    change before.currentIndent = before.indents[parent.val].column
    simpa only [top] using current
  have widthInt : (width before parent : Int) = before.currentIndent := by
    have nonnegative := original.nonnegative
    unfold width
    omega
  have column : before.col = width before parent+1+offset := by
    have syntaxCol := SIndent_col indent
    have actual := corr.col_eq
    omega
  have push : before.currentIndent < (before.col : Int) := by omega
  obtain ⟨noFlow,raw⟩ := dispatchBlockIndicators_dash_scan step
  have arrays : after.indents = before.indents.push {column := (before.col : Int),isSequence := true} := by
    rw [scanBlockEntry_indents noFlow raw]
    simp only [pushSequenceIndent,push,↓reduceIte,ScannerState.emit]
  have size : after.indents.size = before.indents.size+1 := by rw [arrays]; simp
  let child : Fin after.indents.size := ⟨before.indents.size,by omega⟩
  have row : after.indents[child] = {column := (before.col : Int),isSequence := true} := by
    have found : after.indents[before.indents.size]? =
        some {column := (before.col : Int),isSequence := true} := by rw [arrays]; simp
    change after.indents[child.val]? = _ at found
    rw [Array.getElem?_eq_getElem child.isLt] at found
    exact Option.some.inj found
  obtain ⟨slot,token,atSlot,source⟩ := original.compact_dash_source mapping top mono slots corr peek
    step indent (child := child) (by rw [row]; simp)
    (by simpa only [width,row,Int.toNat_natCast] using column)
  exact ⟨child,slot,rfl,row,token,atSlot,source⟩

/-- Preserve the same original sequence slot through a real content dispatch. -/
lemma SeqSlot.content_original {start slot : SurfPos} {before after : ScannerState} {c : Char}
    {oldLevel : Fin before.indents.size} {level : Fin after.indents.size}
    (original : SeqSlot start slot before oldLevel)
    (step : scanNextToken_dispatchContent before c = .ok after)
    (same : level.val = oldLevel.val) : SeqSlot start slot after level := by
  have arrays := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents step
  have row : after.indents[level] = before.indents[oldLevel] := by
    have found : after.indents[oldLevel.val]? = some before.indents[oldLevel] := by
      rw [arrays]
      exact Array.getElem?_eq_getElem oldLevel.isLt
    have current := (congrArg (fun i => after.indents[i]?) same).trans found
    rw [Array.getElem?_eq_getElem level.isLt] at current
    exact Option.some.inj current
  exact original.reindex row (fun _ member _ => (dispatchContent_markedCols step (MarkedColsIn.self before)).mem member)

/-- The strict pendingBlock.h_kslot payload: content and arbitrary remaining
    sequence tail are closed by the original source for every real mark. -/
lemma SeqSlot.pending_block_pack {start slot : SurfPos} {sc : ScannerState}
    {level : Fin sc.indents.size} (original : SeqSlot start slot sc level)
    (bound : ∀ column ∈ markedCols sc, column ≤ width sc level) :
    ∀ nv ∈ markedCols sc, ∀ mid, SBlockIndented (width sc level) .blockIn slot mid →
      ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start nv ending := by
  intro nv marked mid node ending tail
  exact original.resume ending ⟨mid,node,tail⟩ nv marked (bound nv marked)

/-- The strict pendingBlockContent.h_kslot payload from an actually produced
    completed item, with its original sequence source and surviving marks. -/
lemma SeqSlot.pending_content_pack {start slot gram : SurfPos} {sc : ScannerState}
    {level : Fin sc.indents.size} (original : SeqSlot start slot sc level)
    (bound : ∀ column ∈ markedCols sc, column ≤ width sc level)
    (item : ∀ mid, SSLComments gram mid → SBlockIndented (width sc level) .blockIn slot mid) :
    ∀ nv ∈ markedCols sc, ∀ mid, SSLComments gram mid →
      ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start nv ending := by
  intro nv marked mid comments ending tail
  exact original.pending_block_pack bound nv marked mid (item mid comments) ending tail

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
