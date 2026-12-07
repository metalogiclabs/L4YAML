import OriginalSequencePending
import ActualNestedSequence
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackCover
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The SAME root/frame invariant survives an actual proper nested dash,
with no fixed depth and no after-source/owner/grammar/path premises. -/
lemma OriginalSequencePending.actual_push {start rootSlot : SurfPos} {prior events : List Event}
    {before prep after : ScannerState} {root : Fin before.indents.size}
    (current : OriginalSequencePending start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '-' = .ok (some after))
    (right : before.currentIndent < (prep.col:Int)) :
    ∃ returned : Fin after.indents.size, returned.val = root.val ∧
      OriginalSequencePending start prior events after returned rootSlot := by
  obtain ⟨oldSlot,oldLevel,_,_,_,oldTop,oldColumn,oldCorr,_,_,_,surface,trace⟩ := current.route
  obtain ⟨parent,parentSlot,parentIndex,parentCorr,nested⟩ :=
    (current.trace_origins bundle).actual_nested_dash bundle walk block dispatch right
  have slotEq : parentSlot = oldSlot := ScannerSurfCorr_unique parentCorr oldCorr
  subst parentSlot
  obtain ⟨slot,child,childTop,slotColumn,_,_,atSlot⟩ := nested.phase.origin
  obtain ⟨contextChild,contextSlot,contextTop,proper,contextCorr,_,_,context⟩ := nested.enclosing
  have childEq : contextChild = child := Fin.ext (contextTop.trans childTop.symm)
  have currentSlotEq : contextSlot = slot := ScannerSurfCorr_unique contextCorr atSlot
  subst contextChild
  subst contextSlot
  have prepRows := preprocess_indents_at_or_right walk (Int.le_of_lt right)
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have push : active.currentIndent < (active.col:Int) := by
    rw [currentIndent_of_indents_eq (activeRows.trans prepRows),activeCol]
    exact right
  have raw : scanBlockEntry active = .ok after := (dispatchBlockIndicators_dash_scan dispatch).2
  let newRow : IndentEntry := {column := (prep.col:Int),isSequence := true}
  have arrays : after.indents = before.indents.push newRow := by
    rw [scanBlockEntry_indents activeBlock raw]
    unfold pushSequenceIndent
    rw [ite_eq_left push]
    simp only [ScannerState.emit,activeRows,prepRows,activeCol,newRow]
  have size : after.indents.size = before.indents.size+1 := by rw [arrays]; simp
  let returned : Fin after.indents.size := ⟨root.val,by have := root.isLt; omega⟩
  have rootFound : after.indents[root.val]? = some before.indents[root] :=
    (congrArg (fun array : Array IndentEntry => array[root.val]?) arrays).trans (Array.getElem?_push_lt root.isLt)
  have rootRow : after.indents[returned] = before.indents[root] := by
    rw [Array.getElem?_eq_getElem returned.isLt] at rootFound
    exact Option.some.inj rootFound
  have rootWidths : width after returned = width before root := by simp only [width,rootRow]
  have parentSame : parent.val = oldLevel.val := parentIndex.trans oldTop.symm
  have parentFound : after.indents[parent.val]? = some before.indents[oldLevel] :=
    (congrArg (fun i : Nat => after.indents[i]?) parentSame).trans
      ((congrArg (fun array : Array IndentEntry => array[oldLevel.val]?) arrays).trans (Array.getElem?_push_lt oldLevel.isLt))
  have parentRow : after.indents[parent] = before.indents[oldLevel] := by
    rw [Array.getElem?_eq_getElem parent.isLt] at parentFound
    exact Option.some.inj parentFound
  have parentWidths : width after parent = width before oldLevel := by simp only [width,parentRow]
  have childIndex : child.val = before.indents.size := by omega
  have childFound : after.indents[child.val]? = some newRow :=
    (congrArg (fun i : Nat => after.indents[i]?) childIndex).trans
      ((congrArg (fun array : Array IndentEntry => array[before.indents.size]?) arrays).trans (by simp))
  have childRow : after.indents[child] = newRow := by
    rw [Array.getElem?_eq_getElem child.isLt] at childFound
    exact Option.some.inj childFound
  have childWidth : width after child = prep.col := by simp only [width,childRow,newRow,Int.toNat_natCast]
  have path : sequenceFramePath after returned = FrameLevel.seq (width after child)::sequenceFramePath before root := by
    have actual := sequenceFramePath_push arrays (show returned.val = root.val from rfl) rootRow
    simpa only [rowFrame,newRow,Bool.true_eq,ite_true,Int.toNat_natCast,childWidth] using actual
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
  have higher : ∀ level : Fin after.indents.size, returned.val < level.val → after.indents[level].isSequence = true := by
    intro level above
    by_cases old : level.val < before.indents.size
    · let former : Fin before.indents.size := ⟨level.val,old⟩
      have read : after.indents[level.val]? = some before.indents[former] :=
        (congrArg (fun array : Array IndentEntry => array[level.val]?) arrays).trans (Array.getElem?_push_lt old)
      rw [Array.getElem?_eq_getElem level.isLt] at read
      have row := Option.some.inj read
      change (after.indents[level.val]'level.isLt).isSequence = true
      rw [row]
      exact current.higher former above
    · have same : level.val = child.val := by have := level.isLt; omega
      have equal : level = child := Fin.ext same
      subst level
      rw [childRow]
  have ordered : ∀ frame ∈ sequenceFramePath before root, frame.width ≤ width after child := by
    intro frame member
    have lower := sequenceFramePath_width bundle.mono frame member
    have upper := Int.toNat_le_toNat (Int.le_of_lt right)
    rw [Int.toNat_natCast] at upper
    rw [childWidth]
    exact Nat.le_trans lower upper
  obtain ⟨liveSlot,liveLevel,blockPos,closed,opened,liveTop,_,_,liveCorr,state,pending,coupled⟩ := nested.phase.phase.active
  have liveSlotEq : liveSlot = slot := ScannerSurfCorr_unique liveCorr atSlot
  have liveLevelEq : liveLevel = child := Fin.ext (liveTop.trans childTop.symm)
  subst liveSlot
  subst liveLevel
  have surfaceTarget : SeqFill after returned rootSlot = SeqFill before root rootSlot := by
    funext ending
    simp only [SeqFill,rootWidths]
  have traceTarget : TraceSeqFill after returned rootSlot = TraceSeqFill before root rootSlot := by
    funext ending actual
    simp only [TraceSeqFill,rootWidths]
  refine ⟨returned,rfl,current.original.reindex rootRow (fun c member _ => cover c member),
    current.retained.reindex rootRow (fun c member _ => cover c member),?_,higher,
    nested.phase.phase.sources,nested.phase.phase.next,nested.phase.phase.offer,nested.phase.phase.nic,
    slot,child,blockPos,closed,opened,childTop,slotColumn,atSlot,state,pending,coupled,?_,?_⟩
  · intro column member
    simpa only [rootWidths] using current.marks column (cover column member)
  · intro ending item
    -- Only the S half is needed here; build it directly through substitution.
    have own : KeyFrames (SBlockIndented (width after parent) .blockIn oldSlot)
        [FrameLevel.seq (width after child)] ending := by
      refine .seqLevel _ [] ending (by simp) ?_
      intro final tail
      exact .bottom final (context.surface final ⟨ending,item,tail⟩)
    have result := own.substitute (by intro frame member; simp only [List.mem_singleton] at member; subst frame; exact ordered)
      (fun point complete => surface point (parentWidths ▸ complete))
    rw [surfaceTarget,path]
    simpa only [List.singleton_append] using result
  · intro ending actual item
    have own : TResumeFrames (TBlockIndented (width after parent) .blockIn oldSlot)
        [FrameLevel.seq (width after child)] ending actual := by
      refine .level _ [] ending actual ?_
      intro final future tail
      have actualTail : TCompactSeqTail (width after child) ending final future := by
        simpa only [frameTail,FrameLevel.seq,ite_true] using tail
      exact .bottom final _ (by simpa only [List.nil_append] using
        (context.trace final (actual++future) ⟨ending,actual,future,item,actualTail,rfl⟩))
    have result := own.substitute (fun point completed item => trace point completed (parentWidths ▸ item))
    rw [traceTarget,path]
    simpa only [List.singleton_append] using result

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
