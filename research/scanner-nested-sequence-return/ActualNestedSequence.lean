import NestedSequenceSource
import SequenceTraceOrigins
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

/-- Actual current inner role plus the ORIGINAL outer sequence role and
its grammar context. A mapping-kind outer row is allowed. -/
structure NestedSequenceOrigins (start : SurfPos) (prior : List Event) (sc : ScannerState)
    (parent : Fin sc.indents.size) (parentSlot : SurfPos) : Prop where
  phase : SequenceTraceOrigins start prior sc
  enclosing : ∃ (child : Fin sc.indents.size) (slot : SurfPos),
    child.val = sc.indents.size-1 ∧ parent.val < child.val ∧ ScannerSurfCorr sc slot ∧
    SeqSlotPair start parentSlot prior sc parent ∧ SeqTraceRetain start parentSlot prior sc parent ∧
    SequenceItemContext sc parent child parentSlot slot []

/-- The real proper nested dash produces its source,retained ancestor
callbacks and enclosing grammar context together. No after role or grammar
opening is a premise; the parent is the actual current sequence role. -/
lemma SequenceTraceOrigins.actual_nested_dash {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState}
    (phase : SequenceTraceOrigins start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '-' = .ok (some after))
    (right : before.currentIndent < (prep.col : Int)) : ∃ (parent : Fin after.indents.size) (parentSlot : SurfPos), parent.val = before.indents.size-1 ∧
      ScannerSurfCorr before parentSlot ∧ NestedSequenceOrigins start prior after parent parentSlot := by
  obtain ⟨parentSlot,old,top,parentColumn,original,retained,corr⟩ := phase.origin
  obtain ⟨dash,prepared⟩ := scanNextToken_preprocess_corr before parentSlot corr prep '-' walk
  have arrays := preprocess_indents_at_or_right walk (Int.le_of_lt right)
  let atPrep : Fin prep.indents.size := ⟨old.val,by rw [arrays]; exact old.isLt⟩
  have prepRow : prep.indents[atPrep] = before.indents[old] := by simp only [arrays]; rfl
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activePending : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeTop : active.currentIndent ≤ (active.col : Int) := by
    rw [currentIndent_of_indents_eq (activeRows.trans arrays),activeCol]; exact Int.le_of_lt right
  let atActive : Fin active.indents.size := ⟨old.val,by rw [activeRows,arrays]; exact old.isLt⟩
  have activeRow : active.indents[atActive] = prep.indents[atPrep] := by simp only [activeRows]; rfl
  have sourceActive := (original.preprocess walk prepRow).reindex activeRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have retainedActive := (retained.preprocess walk prepRow).reindex activeRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have raw : scanBlockEntry active = .ok after := (dispatchBlockIndicators_dash_scan dispatch).2
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have base := L4YAML.Proofs.IndentStackBase.preprocess_base walk bundle.base
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono walk bundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by dsimp [active]; split <;> exact sound.slots
  have activeBase : L4YAML.Proofs.IndentStackBase.SentinelBase active := base.of_indents_eq activeRows
  have activeMono : L4YAML.Proofs.IndentStackMono.Mono active := mono.of_indents_eq activeRows
  have activeNic : active.needIndentCheck = false := by
    have nic := preprocess_nic_false_of_noflow before prep '-' walk block
    dsimp [active]; split <;> exact nic
  have afterBase := L4YAML.Proofs.IndentStackBase.scanBlockEntry_base activeBlock raw activeBase
  have lower := scanBlockEntry_col_le_currentIndent activeBlock raw
  have upper := L4YAML.Proofs.IndentStackCover.scanBlockEntry_top_le activeBlock raw activeTop
  have current : after.currentIndent = (active.col : Int) := Int.le_antisymm upper lower
  have lastLt : after.indents.size-1 < after.indents.size := by have := afterBase.size_pos; omega
  let child : Fin after.indents.size := ⟨after.indents.size-1,lastLt⟩
  have currentRow : after.currentIndent = after.indents[child].column := by
    change after.currentIndent = (after.indents[after.indents.size-1]'lastLt).column
    exact L4YAML.Proofs.IndentStackMono.currentIndent_eq_last afterBase.size_pos
  have childColumn : after.indents[child].column = (active.col : Int) := currentRow.symm.trans current
  have childWidth : width after child = dash.col := by
    simp only [width,childColumn,Int.toNat_natCast,activeCol]
    exact prepared.col_eq.symm
  have kept := scanBlockEntry_existing_row activeBlock raw atActive.val atActive.isLt
  let parent : Fin after.indents.size := ⟨old.val,(Array.getElem?_eq_some_iff.mp kept).1⟩
  have parentRow : after.indents[parent] = active.indents[atActive] := by
    rw [Array.getElem?_eq_getElem parent.isLt] at kept
    exact Option.some.inj kept
  have markCover := L4YAML.Proofs.RegisterWitness.scanBlockEntry_markedCols activeBlock raw
    (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active) activeSlots
  have originalAfter : SeqSlotPair start parentSlot prior after parent :=
    sourceActive.reindex parentRow (fun c member _ => markCover.mem member)
  have retainedAfter : SeqTraceRetain start parentSlot prior after parent :=
    retainedActive.reindex parentRow (fun c member _ => markCover.mem member)
  have parentWidth : width after parent = width before old := by simp only [width,parentRow,activeRow,prepRow]
  have slotColumn : parentSlot.col = width after parent+1 := by omega
  have parentNonnegative := original.surface.nonnegative
  have currentBefore : before.currentIndent = before.indents[old].column := by
    change before.currentIndent = before.indents[old.val].column
    simpa only [top] using L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
  have floorGeometry : width after parent+1 ≤ width after child := by
    have col := prepared.col_eq
    have parentWidthInt : (width before old : Int) = before.currentIndent := by
      unfold width
      omega
    omega
  have opening : SequenceItemOpening after parent child parentSlot dash := by
    rcases actual_dash_layout corr phase.phase.next walk prepared block dispatch with compact | landed
    · obtain ⟨offset,indent⟩ := compact
      have cols := L4YAML.Proofs.LandingTab.SIndent_col' indent
      exact .compact (by omega) indent
    · obtain ⟨line,comments,_,indent⟩ := landed
      exact .landed floorGeometry comments (childWidth.symm ▸ indent)
  have markedBound : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c ≤ width after parent := by
    have activeParentTop : atActive.val = active.indents.size-1 := by
      change old.val = active.indents.size-1
      rw [activeRows,arrays]; exact top
    have oldBound := marked_le_top_row activeMono activeParentTop
    intro c member
    have bound := oldBound c (markCover.mem member)
    simpa only [width,parentRow] using bound
  have activeCorr : ScannerSurfCorr active dash := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some '-' := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  obtain ⟨slot,token,safe,atSlot⟩ := dispatchBlockEntry_full_prod active dash activeCorr peek dispatch
  have slotColumn : slot.col = width after child+1 := by
    have literal : slot.col = dash.col+1 := by cases token; rfl
    omega
  have context := opening.context token safe
  have sequenceSource : SeqSlotPair start slot prior after child := by
    simpa only [List.append_nil] using context.child_source originalAfter
      (by rw [childColumn]; omega) (by omega) markedBound
  have childRetained : SeqTraceRetain start slot prior after child := by
    simpa only [List.append_nil] using context.child_retained retainedAfter (by omega) markedBound
  obtain ⟨_,_,blockPos,closed,opened,_,_,_,_,state,_,coupled⟩ := phase.phase.active
  have stateActive : DocBridge.TSLYamlStream start active blockPos closed opened [] :=
    ⟨state.stream,by rw [activeTokens]; exact (preprocess_goOut walk).trans state.events⟩
  have traceRoute : ∀ endingSlot ending events, GLit '-' dash endingSlot → GNot SNsChar endingSlot →
      TBlockIndented (width after child) .blockIn endingSlot ending events →
        TLYamlStream start ending (closed ++ opened ++ events) := by
    intro endingSlot ending events actualToken _ item
    have slotEq : endingSlot = slot := by cases actualToken; cases token; rfl
    subst endingSlot
    have filled : TraceSeqFill after child slot ending events :=
      ⟨ending,events,[],item,.nil _ _,by simp⟩
    simpa only [coupled] using sequenceSource.trace ending events filled
  have floor : IndentFloor after (width after child+1) := by
    refine ⟨(scanBlockEntry_needIndentCheck activeBlock raw).trans activeNic,?_⟩
    have widthNat : width after child = active.col := by simp only [width,childColumn,Int.toNat_natCast]
    unfold minContentIndentOf
    rw [current,widthNat]
    omega
  have next := dispatchBlock_dash_next activeBlock peek dispatch
  obtain ⟨actualSlot,actualToken,_,actualCorr,afterState,afterPending⟩ :=
    TPendingNode.dash_step stateActive activeCorr peek dispatch traceRoute floor next
  have slotEq : actualSlot = slot := ScannerSurfCorr_unique actualCorr atSlot
  subst actualSlot
  have familyActive : MappingSourcePairs start active := (phase.phase.sources.preprocess walk).restrict
    (RowsFrom.of_eq activeRows) (by
      intro c member
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have result : QuestionSequenceProduced start prior after := ⟨familyActive.scanBlockEntry activeBlock raw activeSlots,
    ⟨slot,child,blockPos,closed,opened,rfl,slotColumn,sequenceSource,atSlot,afterState,afterPending,coupled⟩,
    next,scanBlockEntry_offerPred raw,(scanBlockEntry_needIndentCheck activeBlock raw).trans activeNic⟩

  have push : active.currentIndent < (active.col : Int) := by
    rw [currentIndent_of_indents_eq (activeRows.trans arrays),activeCol]; exact right
  have pushed : after.indents = active.indents.push {column := (active.col:Int),isSequence := true} := by
    rw [scanBlockEntry_indents activeBlock raw]
    simp only [pushSequenceIndent,push,↓reduceIte,ScannerState.emit]
  have size : after.indents.size = before.indents.size+1 := by rw [pushed,activeRows,arrays]; simp
  have proper : parent.val < child.val := by
    change old.val < after.indents.size-1
    have := old.isLt
    omega
  exact ⟨parent,parentSlot,top,corr,⟨result,slot,child,rfl,slotColumn,sequenceSource,childRetained,atSlot⟩,
    child,slot,rfl,proper,atSlot,originalAfter,retainedAfter,context⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
