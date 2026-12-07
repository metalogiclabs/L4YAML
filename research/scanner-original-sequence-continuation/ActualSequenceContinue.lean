import SequenceTailAdvance
import SequenceContinueLayout
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- A completed ORIGINAL item and the real same-column following dash
PRODUCE the next sequence role,arbitrary-tail source,recursive original
S/T ancestry and actual live park. No after role,row,owner,source,layout
or desired strict packet is supplied. Mapping-kind indentless rows work. -/
lemma CompletedTraceOrigins.actual_sequence_continue {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState}
    (phase : CompletedTraceOrigins start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '-' = .ok (some after))
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line)
    (sameColumn : before.currentIndent = (prep.col : Int)) : SequenceTraceOrigins start prior after := by
  obtain ⟨oldSlot,old,gram,scan,top,source,retained,corr,whites,itemS,itemT⟩ := phase.origin
  obtain ⟨dash,prepared⟩ := scanNextToken_preprocess_corr before scan corr prep '-' walk
  obtain ⟨line,comments,_,indent⟩ := actual_sequence_continuation_layout corr whites next nic real later
    walk prepared block dispatch
  have prepRows := preprocess_indents_at_or_right walk (Int.le_of_eq sameColumn)
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have activeCurrent : active.currentIndent = (active.col : Int) := by
    rw [currentIndent_of_indents_eq (activeRows.trans prepRows),activeCol]
    exact sameColumn
  have raw : scanBlockEntry active = .ok after := (dispatchBlockIndicators_dash_scan dispatch).2
  have afterRows : after.indents = before.indents := by
    rw [scanBlockEntry_indents activeBlock raw]
    unfold pushSequenceIndent
    rw [ite_eq_right (by omega)]
    exact activeRows.trans prepRows
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by dsimp [active]; split <;> exact sound.slots
  have afterCover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have activeMark := (L4YAML.Proofs.RegisterWitness.scanBlockEntry_markedCols activeBlock raw
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active) activeSlots).mem member
    have prepMark : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using activeMark
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem prepMark
  let level : Fin after.indents.size := ⟨old.val,by rw [afterRows]; exact old.isLt⟩
  have row : after.indents[level] = before.indents[old] := by simp only [afterRows]; rfl
  have widths : width after level = width before old := by simp only [width,row]
  have levelTop : level.val = after.indents.size-1 := by change old.val = after.indents.size-1; simpa only [afterRows] using top
  have currentRow : before.currentIndent = before.indents[old].column := by
    change before.currentIndent = before.indents[old.val].column
    simpa only [top] using L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
  have positive := source.surface.nonnegative
  have atColumn : width after level = prep.col := by unfold width; rw [row]; omega
  have sourceAfter := source.reindex row (fun c member _ => afterCover c member)
  have retainedAfter := retained.reindex row (fun c member _ => afterCover c member)
  have activeCorr : ScannerSurfCorr active dash := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some '-' := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  obtain ⟨slot,token,safe,atSlot⟩ := dispatchBlockEntry_full_prod active dash activeCorr peek dispatch
  have indentation : SIndent (width after level) line dash := by
    simpa only [atColumn,prepared.col_eq] using indent
  have completedS : SBlockIndented (width after level) .blockIn oldSlot line := widths.symm ▸ itemS line comments
  have completedT : TBlockIndented (width after level) .blockIn oldSlot line [] := widths.symm ▸ itemT line comments
  have nextSource : SeqSlotPair start slot prior after level := by
    simpa only [List.append_nil] using sourceAfter.following_dash completedS completedT indentation token safe
  have nextRetained : SeqTraceRetain start slot prior after level := by
    simpa only [List.append_nil] using retainedAfter.following_dash completedS completedT indentation token safe
  obtain ⟨_,_,blockPos,_,_,closed,opened,_,_,_,_,_,_,state,_,coupled⟩ := phase.phase.active
  have stateActive : DocBridge.TSLYamlStream start active blockPos closed opened [] :=
    ⟨state.stream,by rw [activeTokens]; exact (preprocess_goOut walk).trans state.events⟩
  have route : ∀ actualSlot ending events, GLit '-' dash actualSlot → GNot SNsChar actualSlot →
      TBlockIndented (width after level) .blockIn actualSlot ending events →
        TLYamlStream start ending (closed++opened++events) := by
    intro actualSlot ending events actualToken _ node
    have same : actualSlot = slot := by cases actualToken; cases token; rfl
    subst actualSlot
    simpa only [coupled] using nextSource.trace ending events
      ⟨ending,events,[],node,.nil _ _,by simp⟩
  have activeNic : active.needIndentCheck = false := by
    have observed := preprocess_nic_false_of_noflow before prep '-' walk block
    dsimp [active]; split <;> exact observed
  have afterNic : after.needIndentCheck = false := (scanBlockEntry_needIndentCheck activeBlock raw).trans activeNic
  have floor : IndentFloor after (width after level+1) := by
    refine ⟨afterNic,?_⟩
    unfold minContentIndentOf
    rw [currentIndent_of_indents_eq afterRows,atColumn,sameColumn]
    omega
  have afterNext := dispatchBlock_dash_next activeBlock peek dispatch
  obtain ⟨actualSlot,_,_,actualCorr,afterState,afterPending⟩ :=
    TPendingNode.dash_step stateActive activeCorr peek dispatch route floor afterNext
  have sameSlot : actualSlot = slot := ScannerSurfCorr_unique actualCorr atSlot
  subst actualSlot
  have slotColumn : slot.col = width after level+1 := by
    have literal : slot.col = dash.col+1 := by cases token; rfl
    rw [prepared.col_eq] at literal
    omega
  have family := phase.phase.sources.restrict (RowsFrom.of_eq afterRows) afterCover
  have afterPhase : QuestionSequenceProduced start prior after :=
    ⟨family,⟨slot,level,blockPos,closed,opened,levelTop,slotColumn,nextSource,atSlot,afterState,afterPending,coupled⟩,
      afterNext,scanBlockEntry_offerPred raw,afterNic⟩
  exact ⟨afterPhase,slot,level,levelTop,slotColumn,nextSource,nextRetained,atSlot⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
