import OriginalSequenceQuestion
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Original root and NEW map-key provenance stay together with the
map→outer-item route over ACTUAL frames. Every outer future tail stays open.
The new mapping mark is above root;it is paid by the focus's produced source,
not by weakening the old sequence mark bound or inventing an older owner. -/
structure OriginalSequenceMapPending (start : SurfPos) (prior events : List Event)
    (sc : ScannerState) (root : Fin sc.indents.size) (rootSlot : SurfPos) : Prop where
  original : SeqSlotPair start rootSlot prior sc root
  retained : SeqTraceRetain start rootSlot prior sc root
  focus : ∃ (first : SurfPos) (child : Fin sc.indents.size), root.val < child.val ∧
    QuestionTraceAt start (prior++events) sc first child ∧
    (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column ≤ width sc root ∨ column = width sc child) ∧
    (∀ level : Fin sc.indents.size, root.val < level.val → level.val < child.val →
      sc.indents[level].isSequence = true) ∧
    (∀ ending, SCompactMap (width sc child) first ending →
      KeyFrames (SeqFill sc root rootSlot) (sequenceFramePath sc root).tail ending) ∧
    (∀ ending actual, TCompactMap (width sc child) first ending actual →
      TResumeFrames (TraceSeqFill sc root rootSlot) (sequenceFramePath sc root).tail ending (events++actual))

lemma OriginalSequenceMapPending.question_origins {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceMapPending start prior events sc root rootSlot) :
    QuestionTraceOrigins start (prior++events) sc := by
  obtain ⟨_,_,_,question,_,_,_,_⟩ := current.focus
  exact question.to_origins

/-- Actual '?' produces BOTH new-key ownership and the SAME original outer
resumption context. No after root/source/owner/grammar/path/opening premise. -/
lemma OriginalSequencePending.actual_question_frames {start rootSlot : SurfPos}
    {prior events : List SerializationWellFormed.Event} {before prep after : ScannerState}
    {root : Fin before.indents.size}
    (phase : OriginalSequencePending start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'?')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (right : before.currentIndent < (prep.col : Int)) : ∃ returned : Fin after.indents.size, returned.val = root.val ∧
      OriginalSequenceMapPending start prior events after returned rootSlot := by
  obtain ⟨slot,old,top,column,corr,original,retained⟩ := phase.original_source bundle
  have arrays := preprocess_indents_at_or_right walk (Int.le_of_lt right)
  obtain ⟨question,prepared⟩ := scanNextToken_preprocess_corr before slot corr prep '?' walk
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activePending : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have rows : active.indents = before.indents := activeRows.trans arrays
  have current : active.currentIndent = before.currentIndent := currentIndent_of_indents_eq rows
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have push : active.currentIndent < (active.col : Int) := by rw [current,activeCol]; exact right
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have raw : scanKey active = .ok after := dispatchBlock_question_scanKey dispatch
  have size := scanKey_push_size activeBlock raw push
  let atPrep : Fin prep.indents.size := ⟨old.val,by rw [arrays]; exact old.isLt⟩
  let atActive : Fin active.indents.size := ⟨old.val,by rw [rows]; exact old.isLt⟩
  let parent : Fin after.indents.size := ⟨old.val,by rw [size,rows]; have := old.isLt; omega⟩
  let child : Fin after.indents.size := ⟨active.indents.size,by omega⟩
  have prepRow : prep.indents[atPrep] = before.indents[old] := by simp only [arrays]; rfl
  have activeRow : active.indents[atActive] = prep.indents[atPrep] := by simp only [activeRows]; rfl
  have activeOriginal := (original.preprocess walk prepRow).reindex activeRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have retainedPrep := retained.reindex prepRow (fun _ member _ =>
    (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem member)
  have retainedActive := retainedPrep.reindex activeRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have family : MappingSourcePairs start active := (phase.sources.preprocess walk).restrict
    (RowsFrom.of_eq activeRows) (by
      intro c member
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have parentRow : after.indents[parent] = before.indents[old] := by
    have found := scanKey_existing_row activeBlock raw atActive.val atActive.isLt
    rw [Array.getElem?_eq_getElem parent.isLt] at found
    exact (Option.some.inj found).trans (activeRow.trans prepRow)
  have childRow : after.indents[child] = {column := (active.col : Int),isSequence := false} := by
    have found : after.indents[child.val]? = some {column := (active.col : Int),isSequence := false} := by
      change after.indents[active.indents.size]? = _
      rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents activeBlock raw]
      unfold pushMappingIndent
      simp [push,ScannerState.emit]
    rw [Array.getElem?_eq_getElem child.isLt] at found
    exact Option.some.inj found
  have parentWidth : width after parent = width before old := by simp only [width,parentRow]
  have childWidth : width after child = question.col := by
    simp only [width,childRow,Int.toNat_natCast,activeCol]
    exact prepared.col_eq.symm
  have slotColumn : slot.col = width after parent+1 := by
    rw [parentWidth]
    exact column
  have proper : width after parent < width after child := by
    have lower := row_le_top bundle.mono bundle.base old
    have positive := original.surface.nonnegative
    have posCol := prepared.col_eq
    have widthLower : (width before old : Int) ≤ before.currentIndent := by unfold width; omega
    omega
  have opening := MapOpening.of_actual_question_layout corr phase.next walk prepared block dispatch
    slotColumn childWidth proper
  obtain ⟨routeSlot,routeLevel,blockPos,closed,opened,routeTop,_,routeCorr,state,_,coupled,surface,trace⟩ := phase.route
  have slotEq : routeSlot = slot := ScannerSurfCorr_unique routeCorr corr
  have levelEq : routeLevel = old := Fin.ext (routeTop.trans top.symm)
  subst routeSlot
  subst routeLevel
  have currentState : DocBridge.TSLYamlStream start active blockPos closed opened [] :=
    ⟨state.stream,by rw [activeTokens]; exact (preprocess_goOut walk).trans state.events⟩
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have base := L4YAML.Proofs.IndentStackBase.preprocess_base walk bundle.base
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono walk bundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by dsimp [active]; split <;> exact sound.slots
  have activeBase : L4YAML.Proofs.IndentStackBase.SentinelBase active := base.of_indents_eq activeRows
  have activeMono : L4YAML.Proofs.IndentStackMono.Mono active := by
    unfold L4YAML.Proofs.IndentStackMono.Mono
    rw [activeRows]; exact mono
  have activeNic : active.needIndentCheck = false := by
    have nic := preprocess_nic_false_of_noflow before prep '?' walk block
    dsimp [active]; split <;> exact nic
  have questionAt := paired_sequence_question_push_at family activeOriginal retainedActive currentState coupled
    (corr_of_allowDirectives_update prepared) (by
      have peek := preprocess_some_peek walk
      dsimp [active]; split <;> exact peek) activeBlock dispatch activeSlots activeBase activeMono
      activeNic push rfl rfl (by dsimp [child,parent]; rw [rows]; omega) opening

  let returned : Fin after.indents.size := ⟨root.val,by rw [size,rows]; have := root.isLt; omega⟩
  let rootPrep : Fin prep.indents.size := ⟨root.val,by rw [arrays]; exact root.isLt⟩
  let rootActive : Fin active.indents.size := ⟨root.val,by rw [rows]; exact root.isLt⟩
  have rootPrepRow : prep.indents[rootPrep] = before.indents[root] := by simp only [arrays]; rfl
  have rootActiveRow : active.indents[rootActive] = prep.indents[rootPrep] := by simp only [activeRows]; rfl
  have rootAfterRow : after.indents[returned] = before.indents[root] := by
    have found := scanKey_existing_row activeBlock raw rootActive.val rootActive.isLt
    rw [Array.getElem?_eq_getElem returned.isLt] at found
    exact (Option.some.inj found).trans (rootActiveRow.trans rootPrepRow)
  have rootWidths : width after returned = width before root := by simp only [width,rootAfterRow]
  have rootActiveWidths : width active rootActive = width before root := by
    simp only [width,rootActiveRow,rootPrepRow]
  have rootProper : width before root < active.col := by
    have ordered := row_le_top bundle.mono bundle.base root
    have nonnegative := phase.original.surface.nonnegative
    rw [activeCol]
    unfold width
    omega
  have rootOriginalPrep := phase.original.preprocess walk rootPrepRow
  have rootOriginalActive := rootOriginalPrep.reindex rootActiveRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have rootRetainedPrep := phase.retained.reindex rootPrepRow (fun _ member _ =>
    (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem member)
  have rootRetainedActive := rootRetainedPrep.reindex rootActiveRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have rootOriginal := rootOriginalActive.scanKey activeBlock raw activeSlots activeBase
    (Int.le_of_lt push) (level := returned) rfl (by rw [rootActiveWidths]; exact rootProper)
  have rootRetained := rootRetainedActive.scanKey activeBlock raw activeSlots activeBase
    (Int.le_of_lt push) (level := returned) rfl (by rw [rootActiveWidths]; exact rootProper)
  let newRow : IndentEntry := {column := (prep.col:Int),isSequence := false}
  have pushed : after.indents = before.indents.push newRow := by
    rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents activeBlock raw]
    unfold pushMappingIndent
    rw [ite_eq_left push]
    simp only [ScannerState.emit,rows,activeCol,newRow]
  have path := sequenceFramePath_push pushed (show returned.val = root.val from rfl) rootAfterRow
  have tailPath : (sequenceFramePath after returned).tail = sequenceFramePath before root := by
    rw [path]
    rfl
  have surfaceTarget : SeqFill after returned rootSlot = SeqFill before root rootSlot := by
    funext ending
    simp only [SeqFill,rootWidths]
  have traceTarget : TraceSeqFill after returned rootSlot = TraceSeqFill before root rootSlot := by
    funext ending actual
    simp only [TraceSeqFill,rootWidths]
  refine ⟨returned,rfl,rootOriginal,rootRetained,question,child,?_,questionAt,?_,?_,?_,?_⟩
  · dsimp [returned,child]
    rw [rows]
    exact root.isLt
  · intro column member
    have mark := (L4YAML.Proofs.RegisterWitness.scanKey_markedCols activeBlock raw activeSlots activeBase
      (Int.le_of_lt push) (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active)).mem member
    simp only [List.mem_cons] at mark
    rcases mark with own | older
    · right
      have actualOwn : column = active.col := by simpa only [Int.toNat_natCast] using own
      rw [actualOwn,activeCol,childWidth]
      exact prepared.col_eq.symm
    · left
      have atPrep : column ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
        simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using older
      have beforeMark := (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
        (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem atPrep
      simpa only [rootWidths] using phase.marks column beforeMark
  · intro level above below
    have bound : level.val < before.indents.size := by
      dsimp [child] at below
      simpa only [rows] using below
    let former : Fin before.indents.size := ⟨level.val,bound⟩
    have found : after.indents[level.val]? = some before.indents[former] :=
      (congrArg (fun entries : Array IndentEntry => entries[level.val]?) pushed).trans
        (Array.getElem?_push_lt bound)
    rw [Array.getElem?_eq_getElem level.isLt] at found
    have actualRow := Option.some.inj found
    change (after.indents[level.val]'level.isLt).isSequence = true
    rw [actualRow]
    exact phase.higher former above
  · intro ending body
    rw [surfaceTarget,tailPath]
    exact opening.sequence_frames (fun ending item => surface ending (parentWidth ▸ item)) ending body
  · intro ending actual body
    rw [traceTarget,tailPath]
    exact opening.trace_sequence_frames
      (fun ending actual item => trace ending actual (parentWidth ▸ item)) ending actual body

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
