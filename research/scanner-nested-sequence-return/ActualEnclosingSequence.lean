import NestedSequenceLeaf
import PreprocessEnclosingRow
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

/-- The actual completed INNER item reconstructs its ORIGINAL enclosing
item through the retained context. Real dedenting preprocessing selects
the enclosing row and the next dash produces its resumed arbitrary-tail
S/T source and live park. No after grammar,source,owner or row premise. -/
lemma NestedSequenceCompletedOrigins.actual_enclosing_dash {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState}
    {old : Fin before.indents.size} {oldSlot : SurfPos}
    (phase : NestedSequenceCompletedOrigins start prior before old oldSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '-' = .ok (some after))
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line)
    (nonzero : before.col ≠ 0)
    (landingColumn : before.indents[old].column = (prep.col : Int)) : SequenceTraceOrigins start prior after := by
  obtain ⟨child,innerSlot,gram,scan,childTop,proper,source,retained,context,_,_,corr,whites,itemS,itemT⟩ := phase.origin
  obtain ⟨dash,prepared⟩ := scanNextToken_preprocess_corr before scan corr prep '-' walk
  obtain ⟨line,comments,_,indent⟩ := actual_sequence_continuation_layout corr whites next nic real later
    walk prepared block dispatch
  obtain ⟨atPrep,indexPrep,prepOriginalRow,prepTop⟩ := preprocess_original_top old bundle corr whites next nic real later nonzero walk block landingColumn
  have prepCurrent : prep.currentIndent = (prep.col:Int) := by
    have current := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last
      (L4YAML.Proofs.IndentStackBase.preprocess_base walk bundle.base).size_pos
    have topRow : prep.currentIndent = prep.indents[atPrep].column := by
      change prep.currentIndent = prep.indents[atPrep.val].column
      simpa only [prepTop] using current
    rw [topRow,prepOriginalRow,landingColumn]
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have activeCurrent : active.currentIndent = (active.col : Int) := by
    rw [currentIndent_of_indents_eq activeRows,activeCol]
    exact prepCurrent
  have raw : scanBlockEntry active = .ok after := (dispatchBlockIndicators_dash_scan dispatch).2
  have afterRows : after.indents = prep.indents := by
    rw [scanBlockEntry_indents activeBlock raw]
    unfold pushSequenceIndent
    rw [ite_eq_right (by omega)]
    exact activeRows
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by dsimp [active]; split <;> exact sound.slots
  have afterPrepCover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
    intro c member
    have activeMark := (L4YAML.Proofs.RegisterWitness.scanBlockEntry_markedCols activeBlock raw
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active) activeSlots).mem member
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using activeMark
  let level : Fin after.indents.size := ⟨atPrep.val,by rw [afterRows]; exact atPrep.isLt⟩
  have afterPrepRow : after.indents[level] = prep.indents[atPrep] := by simp only [afterRows]; rfl
  have row : after.indents[level] = before.indents[old] := afterPrepRow.trans prepOriginalRow
  have widths : width after level = width before old := by simp only [width,row]
  have levelTop : level.val = after.indents.size-1 := by
    change atPrep.val = after.indents.size-1
    simpa only [afterRows] using prepTop
  have atColumn : width after level = prep.col := by simp only [width,row,landingColumn,Int.toNat_natCast]
  have sourceAfter := (source.preprocess walk prepOriginalRow).reindex afterPrepRow (fun c member _ => afterPrepCover c member)
  have retainedAfter := (retained.preprocess walk prepOriginalRow).reindex afterPrepRow (fun c member _ => afterPrepCover c member)
  have activeCorr : ScannerSurfCorr active dash := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some '-' := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  obtain ⟨slot,token,safe,atSlot⟩ := dispatchBlockEntry_full_prod active dash activeCorr peek dispatch
  have indentation : SIndent (width after level) line dash := by
    simpa only [atColumn,prepared.col_eq] using indent
  have enclosingItem := context.completed (itemS line comments) (itemT line comments)
  have completedS : SBlockIndented (width after level) .blockIn oldSlot line := widths.symm ▸ enclosingItem.1
  have completedT : TBlockIndented (width after level) .blockIn oldSlot line [] := by
    simpa only [List.nil_append] using (widths.symm ▸ enclosingItem.2)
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
    rw [currentIndent_of_indents_eq afterRows,atColumn,prepCurrent]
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
  have family := (phase.phase.sources.preprocess walk).restrict (RowsFrom.of_eq afterRows) afterPrepCover
  have afterPhase : QuestionSequenceProduced start prior after :=
    ⟨family,⟨slot,level,blockPos,closed,opened,levelTop,slotColumn,nextSource,atSlot,afterState,afterPending,coupled⟩,
      afterNext,scanBlockEntry_offerPred raw,afterNic⟩
  exact ⟨afterPhase,slot,level,levelTop,slotColumn,nextSource,nextRetained,atSlot⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
