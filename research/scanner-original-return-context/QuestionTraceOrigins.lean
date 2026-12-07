import TraceRetentionTransport
import ActualQuestionPush
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Current question plus original trace-return provenance, at an actual
    row. No saved scanner state, phase flag or independent stack. -/
structure QuestionTraceOrigins (start : SurfPos) (prior : List Event) (sc : ScannerState) : Prop where
  phase : QuestionSourcePairs start prior sc
  origin : ∃ (question slot : SurfPos) (level : Fin sc.indents.size),
    level.val = sc.indents.size-1 ∧ question.col = width sc level ∧
    GLit '?' question slot ∧ ScannerSurfCorr sc slot ∧
    MapSourcePair start question prior sc level ∧ MapTraceRetain start question prior sc level

lemma QuestionTraceOrigins.parent {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (current : QuestionTraceOrigins start prior sc) :
    ∃ (question slot : SurfPos) (level : Fin sc.indents.size),
      level.val = sc.indents.size-1 ∧ question.col = width sc level ∧
      GLit '?' question slot ∧ ScannerSurfCorr sc slot ∧
      MapSourcePair start question prior sc level ∧ ParentSlotPair start slot prior sc level ∧
      ParentTraceRetain start slot prior sc level := by
  obtain ⟨question,slot,level,top,column,token,corr,source,retained⟩ := current.origin
  have mapping := question_frame_kind current.phase.produced.1 top
  have parent := source.question_parent_pair mapping (GStar.nil _) (TStar.nil _) token
  exact ⟨question,slot,level,top,column,token,corr,source,
    by simpa only [List.append_nil] using parent,MapTraceRetain.question source retained mapping token⟩

lemma seed_question_trace_origins (input : String) {prep after : ScannerState}
    (walk : scanNextToken_preprocess (scanSeed input) = .ok (some (prep,'?')))
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (step : scanNextToken (scanSeed input) = .ok (some after)) :
    QuestionTraceOrigins ⟨input.toList,0⟩ [] after := by
  obtain ⟨phase,question,slot,level,top,column,token,corr,source,retained,_⟩ :=
    seed_question_original_trace_parent input walk dispatch step
  exact ⟨phase,question,slot,level,top,column,token,corr,source,retained⟩

/-- Actual deeper question PRODUCTION and preservation of original trace
    owners, with no after-row/source/opening/retained-owner premise. -/
lemma QuestionTraceOrigins.actual_question_push {start : SurfPos}
    {prior : List SerializationWellFormed.Event} {before prep after : ScannerState}
    (phase : QuestionTraceOrigins start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'?')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (right : before.currentIndent < (prep.col : Int)) : QuestionTraceOrigins start prior after := by
  obtain ⟨oldQuestion,slot,old,top,column,token,corr,_,original,retained⟩ := phase.parent
  have keyTop : before.explicitKeyCol ≤ before.currentIndent := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,keyAt,_⟩ := phase.phase.produced.1
    exact Int.le_of_eq keyAt
  have arrays := preprocess_arrays_of_right walk keyTop right
  obtain ⟨question,prepared⟩ := scanNextToken_preprocess_corr before slot corr prep '?' walk
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activePending : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have rows : active.indents = before.indents := activeRows.trans arrays.1
  have current : active.currentIndent = before.currentIndent := currentIndent_of_indents_eq rows
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have push : active.currentIndent < (active.col : Int) := by rw [current,activeCol]; exact right
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have raw : scanKey active = .ok after := dispatchBlock_question_scanKey dispatch
  have size := scanKey_push_size activeBlock raw push
  let atPrep : Fin prep.indents.size := ⟨old.val,by rw [arrays.1]; exact old.isLt⟩
  let atActive : Fin active.indents.size := ⟨old.val,by rw [rows]; exact old.isLt⟩
  let parent : Fin after.indents.size := ⟨old.val,by rw [size,rows]; have := old.isLt; omega⟩
  let child : Fin after.indents.size := ⟨active.indents.size,by omega⟩
  have prepRow : prep.indents[atPrep] = before.indents[old] := by simp only [arrays.1]; rfl
  have activeRow : active.indents[atActive] = prep.indents[atPrep] := by simp only [activeRows]; rfl
  have activeOriginal := (original.preprocess walk prepRow).reindex activeRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have retainedActive := (retained.preprocess walk prepRow).reindex activeRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have family : MappingSourcePairs start active := (phase.phase.sources.preprocess walk).restrict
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
    have literal : slot.col = oldQuestion.col+1 := by cases token; rfl
    omega
  have proper : width after parent < width after child := by
    have lower := row_le_top bundle.mono bundle.base old
    have positive := original.surface.nonnegative
    have posCol := prepared.col_eq
    have widthLower : (width before old : Int) ≤ before.currentIndent := by unfold width; omega
    omega
  have opening := MapOpening.of_actual_question_layout corr phase.phase.next walk prepared block dispatch
    slotColumn childWidth proper
  obtain ⟨frame,sources,q,p,level,_,_,_,_,_,_,_,_,blockPos,closed,opened,state,pending,coupled⟩ := phase.phase.produced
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
  have result := paired_question_push family activeOriginal currentState coupled
    (corr_of_allowDirectives_update prepared) (by
      have peek := preprocess_some_peek walk
      dsimp [active]; split <;> exact peek) activeBlock dispatch activeSlots activeBase activeMono
      activeNic push rfl rfl (by dsimp [child,parent]; rw [rows]; omega) opening

  have afterMono := L4YAML.Proofs.IndentStackMono.scanKey_mono activeBlock raw activeMono activeBase
  have properActive : width active atActive < active.col := by
    have atWidth : width active atActive = width before old := by simp only [width,activeRow,prepRow]
    rw [atWidth,activeCol]
    rw [parentWidth,childWidth] at proper
    have colEq := prepared.col_eq
    omega
  have adjacent : child.val = parent.val+1 := by dsimp [child,parent]; rw [rows]; omega
  have parentSource := activeOriginal.scanKey activeBlock raw activeSlots activeBase
    (Int.le_of_lt push) (next := parent) rfl properActive
  have parentRetained := retainedActive.scanKey activeBlock raw activeSlots activeBase
    (Int.le_of_lt push) (level := parent) rfl properActive
  have source := MapSourcePair.of_parent parentSource opening afterMono adjacent
  have traceOrigins := ParentTraceRetain.map parentRetained opening afterMono adjacent
  obtain ⟨value,literal,corrValue⟩ := dispatchBlockKey_full_prod active question
    (corr_of_allowDirectives_update prepared) (by
      have peek := preprocess_some_peek walk
      dsimp [active]; split <;> exact peek) dispatch
  exact ⟨result,question,value,child,(by dsimp [child]; omega),childWidth.symm,literal,corrValue,source,traceOrigins⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
