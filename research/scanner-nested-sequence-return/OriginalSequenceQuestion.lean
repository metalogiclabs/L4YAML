import ActualSequenceQuestion
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
/-- Actual proper '?' in ANY established pending original sequence subtree
produces the new map's original paired source,OWN question and recursive
trace provenance. All active source/opening/row facts are produced inside;
this does not yet prove the later outer-sequence resumption operator. -/
lemma OriginalSequencePending.actual_question {start rootSlot : SurfPos}
    {prior events : List SerializationWellFormed.Event} {before prep after : ScannerState}
    {root : Fin before.indents.size}
    (phase : OriginalSequencePending start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'?')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (right : before.currentIndent < (prep.col : Int)) : QuestionTraceOrigins start (prior++events) after := by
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
  obtain ⟨_,_,blockPos,closed,opened,_,_,_,state,_,coupled,_,_⟩ := phase.route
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
  exact paired_sequence_question_push family activeOriginal retainedActive currentState coupled
    (corr_of_allowDirectives_update prepared) (by
      have peek := preprocess_some_peek walk
      dsimp [active]; split <;> exact peek) activeBlock dispatch activeSlots activeBase activeMono
      activeNic push rfl rfl (by dsimp [child,parent]; rw [rows]; omega) opening

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
