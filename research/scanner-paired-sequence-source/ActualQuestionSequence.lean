import DashSourceRows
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

/-- Current sequence-role source and trace, at an actual scanner row. The
    role may use a mapping-kind row in an indentless sequence. -/
structure QuestionSequenceProduced (start : SurfPos) (prior : List Event) (sc : ScannerState) : Prop where
  sources : MappingSourcePairs start sc
  active : ∃ (slot : SurfPos) (level : Fin sc.indents.size) (block : SurfPos) (closed opened : List Event),
    level.val = sc.indents.size-1 ∧ slot.col = width sc level+1 ∧ SeqSlotPair start slot prior sc level ∧ ScannerSurfCorr sc slot ∧
    DocBridge.TSLYamlStream start sc block closed opened [] ∧
    TPendingNode start sc false block slot closed opened [] ∧ closed ++ opened = prior
  next : NextIsSep sc
  offer : OfferPred sc.tokens
  nic : sc.needIndentCheck = false

/-- The REAL dash at or right of a current question's top produces the
    original paired sequence source, actual row, geometry, all map sources
    and live T park. No parent/opening/after-row/source/trace is an input. -/
lemma QuestionSourcePairs.actual_dash {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState}
    (phase : QuestionSourcePairs start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '-' = .ok (some after))
    (right : before.currentIndent ≤ (prep.col : Int)) : QuestionSequenceProduced start prior after := by
  obtain ⟨oldQuestion,parentSlot,old,top,column,questionToken,corr,_,original⟩ := phase.parent
  obtain ⟨dash,prepared⟩ := scanNextToken_preprocess_corr before parentSlot corr prep '-' walk
  have arrays := preprocess_indents_at_or_right walk right
  let atPrep : Fin prep.indents.size := ⟨old.val,by rw [arrays]; exact old.isLt⟩
  have prepRow : prep.indents[atPrep] = before.indents[old] := by simp only [arrays]; rfl
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activePending : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeTop : active.currentIndent ≤ (active.col : Int) := by
    rw [currentIndent_of_indents_eq (activeRows.trans arrays),activeCol]; exact right
  let atActive : Fin active.indents.size := ⟨old.val,by rw [activeRows,arrays]; exact old.isLt⟩
  have activeRow : active.indents[atActive] = prep.indents[atPrep] := by simp only [activeRows]; rfl
  have sourceActive := (original.preprocess walk prepRow).reindex activeRow (by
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
  have originalAfter : ParentSlotPair start parentSlot prior after parent :=
    sourceActive.scanBlockEntry activeBlock raw activeSlots rfl
  have parentWidth : width after parent = width before old := by simp only [width,parentRow,activeRow,prepRow]
  have mapping : after.indents[parent].isSequence = false := by
    rw [parentRow,activeRow,prepRow]
    exact question_frame_kind phase.produced.1 top
  have slotColumn : parentSlot.col = width after parent+1 := by
    have literal : parentSlot.col = oldQuestion.col+1 := by cases questionToken; rfl
    omega
  have floorGeometry : width after parent ≤ width after child := by
    have atTop := row_le_top bundle.mono bundle.base old
    have nonnegative := original.surface.nonnegative
    have bound : (width before old : Int) ≤ before.currentIndent := by unfold width; omega
    have col := prepared.col_eq
    omega
  have opening := SeqOpening.of_actual_dash_layout corr phase.next walk prepared block dispatch
    slotColumn childWidth mapping floorGeometry
  have markCover := L4YAML.Proofs.RegisterWitness.scanBlockEntry_markedCols activeBlock raw
    (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active) activeSlots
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
  have sequenceSource : SeqSlotPair start slot prior after child := originalAfter.sequence_source opening
    token safe (by rw [childColumn]; omega) markedBound
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,blockPos,closed,opened,state,_,coupled⟩ := phase.produced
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
  have familyActive : MappingSourcePairs start active := (phase.sources.preprocess walk).restrict
    (RowsFrom.of_eq activeRows) (by
      intro c member
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  exact ⟨familyActive.scanBlockEntry activeBlock raw activeSlots,
    ⟨slot,child,blockPos,closed,opened,rfl,slotColumn,sequenceSource,atSlot,afterState,afterPending,coupled⟩,
    next,scanBlockEntry_offerPred raw,(scanBlockEntry_needIndentCheck activeBlock raw).trans activeNic⟩

/-- The exact first sequence R2 consumer, now from a produced live role. -/
lemma QuestionSequenceProduced.pending_block_pack {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : QuestionSequenceProduced start prior sc) (bundle : ScanBundle sc) :
    ∃ (slot : SurfPos) (level : Fin sc.indents.size),
      ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
        ∀ mid, SBlockIndented (width sc level) .blockIn slot mid →
          ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start column ending := by
  obtain ⟨slot,level,_,_,_,top,_,source,_⟩ := phase.active
  exact ⟨slot,level,source.pending_block_pack (marked_le_top_row bundle.mono top)⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
