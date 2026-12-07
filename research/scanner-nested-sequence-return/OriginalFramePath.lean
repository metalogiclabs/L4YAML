import PreprocessRows
import OriginalFrameSubstitution
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.IndentStackCover
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Every higher frame's kind/width is an ACTUAL row projection. -/
def rowFrame (row : IndentEntry) : FrameLevel :=
  if row.isSequence then .seq row.column.toNat else .map row.column.toNat

lemma rowFrame_width (row : IndentEntry) : (rowFrame row).width = row.column.toNat := by
  unfold rowFrame
  split <;> rfl

/-- The root is an established sequence ROLE,even for a mapping-kind row.
Everything above it comes from actual rows; no independent frame list. -/
def sequenceFramePath (sc : ScannerState) (root : Fin sc.indents.size) : List FrameLevel :=
  ((sc.indents.toList.drop (root.val+1)).map rowFrame).reverse ++ [FrameLevel.seq (width sc root)]

lemma sequenceFramePath_reindex {before after : ScannerState}
    {root : Fin before.indents.size} {returned : Fin after.indents.size}
    (arrays : after.indents = before.indents) (same : returned.val = root.val)
    (original : after.indents[returned] = before.indents[root]) :
    sequenceFramePath after returned = sequenceFramePath before root := by
  have widths : width after returned = width before root := by simp only [width,original]
  simp only [sequenceFramePath]
  rw [widths,same,arrays]

lemma sequenceFramePath_top {sc : ScannerState} {root : Fin sc.indents.size}
    (top : root.val = sc.indents.size-1) :
    sequenceFramePath sc root = [FrameLevel.seq (width sc root)] := by
  have index : root.val+1 = sc.indents.size := by have := root.isLt; omega
  simp only [sequenceFramePath,index,← Array.length_toList,List.drop_length,List.map_nil,List.reverse_nil,List.nil_append]

lemma sequenceFramePath_push {before after : ScannerState} {root : Fin before.indents.size}
    {returned : Fin after.indents.size} {row : IndentEntry}
    (arrays : after.indents = before.indents.push row) (same : returned.val = root.val)
    (original : after.indents[returned] = before.indents[root]) :
    sequenceFramePath after returned = rowFrame row :: sequenceFramePath before root := by
  have widths : width after returned = width before root := by simp only [width,original]
  have bound : root.val+1 ≤ before.indents.toList.length := by simp only [Array.length_toList]; have := root.isLt; omega
  simp only [sequenceFramePath]
  rw [widths,same,arrays,Array.toList_push,List.drop_append_of_le_length bound]
  simp only [List.map_append,List.map_singleton,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append]

/-- RowsFrom already entails prefix identity,not only independent row
membership. This exposes the actual popped suffix without a second stack. -/
lemma RowsFrom.prefix {before after : ScannerState} (rows : RowsFrom after before) :
    ∃ removed, before.indents.toList = after.indents.toList ++ removed := by
  have takeEq : before.indents.toList.take after.indents.size = after.indents.toList := by
    apply List.ext_getElem?
    intro i
    by_cases inside : i < after.indents.size
    · rw [List.getElem?_take_of_lt inside]
      simp only [Array.getElem?_toList]
      rw [rows i after.indents[i] (Array.getElem?_eq_getElem inside),Array.getElem?_eq_getElem inside]
    · have left : (before.indents.toList.take after.indents.size)[i]? = none :=
        List.getElem?_eq_none (by simp only [List.length_take,Array.length_toList]; omega)
      have right : after.indents.toList[i]? = none := by
        rw [Array.getElem?_toList]
        exact Array.getElem?_eq_none (by omega)
      exact left.trans right.symm
  refine ⟨before.indents.toList.drop after.indents.size,?_⟩
  have split := List.take_append_drop after.indents.size before.indents.toList
  rw [takeEq] at split
  exact split.symm

lemma sequenceFramePath_prefix {before after : ScannerState} {root : Fin before.indents.size}
    {returned : Fin after.indents.size} {removed : List IndentEntry}
    (arrays : before.indents.toList = after.indents.toList ++ removed)
    (same : returned.val = root.val) (original : after.indents[returned] = before.indents[root]) :
    sequenceFramePath before root = (removed.map rowFrame).reverse ++ sequenceFramePath after returned := by
  have widths : width before root = width after returned := by simp only [width,original]
  have bound : root.val+1 ≤ after.indents.toList.length := by
    simp only [Array.length_toList]
    have := returned.isLt
    omega
  simp only [sequenceFramePath]
  rw [widths,arrays,List.drop_append_of_le_length bound,← same]
  simp only [List.map_append,List.reverse_append,List.append_assoc]

lemma sequenceFramePath_head {sc : ScannerState} {root active : Fin sc.indents.size}
    (top : active.val = sc.indents.size-1)
    (sequence : root.val < active.val → sc.indents[active].isSequence = true) :
    ∃ rest, sequenceFramePath sc root = FrameLevel.seq (width sc active)::rest := by
  by_cases same : root = active
  · subst root
    exact ⟨[],sequenceFramePath_top top⟩
  · have proper : root.val < active.val := by
      have ne : root.val ≠ active.val := by intro equal; exact same (Fin.ext equal)
      have := root.isLt
      omega
    obtain ⟨rows,row,arrays⟩ := Array.exists_push_of_size_pos (by have := active.isLt; omega : 0 < sc.indents.size)
    have size : sc.indents.size = rows.size+1 := by rw [arrays]; simp
    have index : active.val = rows.size := by omega
    have found : sc.indents[active.val]? = some row := by rw [index,arrays]; simp
    rw [Array.getElem?_eq_getElem active.isLt] at found
    have last : sc.indents[active] = row := Option.some.inj found
    let short : ScannerState := {sc with indents := rows}
    let small : Fin short.indents.size := ⟨root.val,by dsimp [short]; omega⟩
    have bound : root.val < rows.size := by omega
    have kept : sc.indents[root.val]? = some short.indents[small] := by
      have atPush : (rows.push row)[root.val]? = some short.indents[small] := by
        exact Array.getElem?_push_lt bound
      exact (congrArg (fun array : Array IndentEntry => array[root.val]?) arrays).trans atPush
    rw [Array.getElem?_eq_getElem root.isLt] at kept
    have original : sc.indents[root] = short.indents[small] := Option.some.inj kept
    have path := sequenceFramePath_push (before := short) arrays rfl original
    have kind : rowFrame row = FrameLevel.seq (width sc active) := by
      have flag := sequence proper
      rw [last] at flag
      simp only [rowFrame,flag,ite_true,width,last]
    exact ⟨sequenceFramePath short small,by rw [path,kind]⟩

lemma sequenceFramePath_width {sc : ScannerState} {root : Fin sc.indents.size}
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc) :
    ∀ frame ∈ sequenceFramePath sc root, frame.width ≤ sc.currentIndent.toNat := by
  intro frame member
  simp only [sequenceFramePath] at member
  rcases List.mem_append.mp member with higher | bottom
  · have mapped := List.mem_reverse.mp higher
    obtain ⟨row,atDrop,equals⟩ := List.mem_map.mp mapped
    subst frame
    have original : row ∈ sc.indents := by
      have atList := List.mem_of_mem_drop atDrop
      simpa only [Array.mem_toList_iff] using atList
    simpa only [rowFrame_width] using Int.toNat_le_toNat (mono.le_currentIndent row original)
  · have same : frame = FrameLevel.seq (width sc root) := List.mem_singleton.mp bottom
    subst frame
    have lower := mono.le_currentIndent sc.indents[root] (Array.mem_iff_getElem.mpr ⟨root.val,root.isLt,rfl⟩)
    exact Int.toNat_le_toNat lower

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
