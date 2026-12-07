import SameRowHistory
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.CloseStaleExplicitKey
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The non-strict no-pop half of the existing right-opening metadata
    proof. Unlike pendingKeys, indents are unchanged at equality too. -/
lemma preprocess_indents_at_or_right {before prep : ScannerState} {ch : Char}
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (right : before.currentIndent ≤ (prep.col : Int)) : prep.indents = before.indents := by
  obtain ⟨u,skipped,skip,final,cases⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim walk
  have rows := skipToContent_preserves_indents before skipped skip
  have current : skipped.currentIndent = before.currentIndent := currentIndent_of_indents_eq rows
  have col : prep.col = skipped.col := by
    rw [final,closeStaleExplicitKey_col,saveSimpleKey_col]
    rcases cases with rfl | rfl
    · rfl
    · exact unwindIndents_col skipped skipped.col
  have noPop : unwindIndents skipped skipped.col = skipped :=
    L4YAML.Proofs.ColFloor.unwindIndents_id_of_le (by omega)
  rw [final,closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]
  rcases cases with rfl | rfl
  · exact rows
  · change (unwindIndents skipped skipped.col).indents = before.indents
    rw [noPop]; exact rows

/-- Universal same-row question preservation. The original entry history,
    selected current row and actual after source/park are all PRODUCED.
    Caller supplies no after row, history, source or parent. -/
lemma QuestionSourcePairs.actual_same_question_phase {start : SurfPos}
    {prior : List SerializationWellFormed.Event} {before prep after : ScannerState}
    (phase : QuestionSourcePairs start prior before) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'?')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (same : before.currentIndent = (prep.col : Int)) : QuestionSourcePairs start prior after := by
  obtain ⟨_,slot,_,_,_,_,corr,_⟩ := phase.parent
  obtain ⟨question,prepared⟩ := scanNextToken_preprocess_corr before slot corr prep '?' walk
  have sameCol : question.col = before.currentIndent.toNat := by rw [same,Int.toNat_natCast]; exact prepared.col_eq
  obtain ⟨old,top,advanced⟩ := phase.actual_same_question_source walk prepared block dispatch sameCol
  have arrays := preprocess_indents_at_or_right walk (Int.le_of_eq same)
  let atPrep : Fin prep.indents.size := ⟨old.val,by rw [arrays]; exact old.isLt⟩
  have prepRow : prep.indents[atPrep] = before.indents[old] := by simp only [arrays]; rfl
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activePending : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeCurrent : active.currentIndent = (active.col : Int) := by
    rw [currentIndent_of_indents_eq (activeRows.trans arrays),activeCol]; exact same
  let atActive : Fin active.indents.size := ⟨old.val,by rw [activeRows,arrays]; exact old.isLt⟩
  have activeRow : active.indents[atActive] = prep.indents[atPrep] := by simp only [activeRows]; rfl
  have sourceActive := (advanced.preprocess walk prepRow).reindex activeRow (by
    intro column member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have raw : scanKey active = .ok after := dispatchBlock_question_scanKey dispatch
  have noPush : after.indents = active.indents := by
    rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents activeBlock raw]
    unfold pushMappingIndent
    simp [activeCurrent]
  let level : Fin after.indents.size := ⟨old.val,by rw [noPush,activeRows,arrays]; exact old.isLt⟩
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have base := L4YAML.Proofs.IndentStackBase.preprocess_base walk bundle.base
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono walk bundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by dsimp [active]; split <;> exact sound.slots
  have activeBase : L4YAML.Proofs.IndentStackBase.SentinelBase active := base.of_indents_eq activeRows
  have activeMono : L4YAML.Proofs.IndentStackMono.Mono active := mono.of_indents_eq activeRows
  have activeNic : active.needIndentCheck = false := by
    have nic := preprocess_nic_false_of_noflow before prep '?' walk block
    dsimp [active]; split <;> exact nic
  have oldWidth : width before old = before.currentIndent.toNat := by
    have lastLt : before.indents.size-1 < before.indents.size := by have := old.isLt; omega
    have found := congrArg (fun i : Nat => before.indents[i]?) top
    rw [Array.getElem?_eq_getElem old.isLt,Array.getElem?_eq_getElem lastLt] at found
    have current := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last (show 0 < before.indents.size by omega)
    exact (congrArg (fun entry : IndentEntry => entry.column.toNat) (Option.some.inj found)).trans
      (congrArg Int.toNat current.symm)
  have activeWidth : width active atActive = question.col := by
    simp only [width,activeRow,prepRow]
    exact oldWidth.trans sameCol.symm
  have source : MapSourcePair start question prior after level := sourceActive.scanKey activeBlock raw
    activeSlots activeBase (Int.le_of_eq activeCurrent) rfl (by rw [activeWidth,activeCol]; exact Nat.le_of_eq prepared.col_eq)
  have row : after.indents[level] = before.indents[old] := by simp only [noPush,activeRows,arrays]; rfl
  have widths : width after level = question.col := by simp only [width,row]; exact oldWidth.trans sameCol.symm
  have familyActive : MappingSourcePairs start active := (phase.sources.preprocess walk).restrict
    (RowsFrom.of_eq activeRows) (by
      intro column member
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activePending] using member)
  have family := familyActive.scanKey_noPush activeBlock raw activeSlots activeBase activeMono activeCurrent
  have mapping : after.indents[level].isSequence = false := by
    rw [row]; exact question_frame_kind phase.produced.1 top
  have activeCorr : ScannerSurfCorr active question := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some '?' := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  obtain ⟨frame,_,_,_,_,_,_,_,_,_,_,_,_,blockPos,closed,opened,state,_,coupled⟩ := phase.produced
  have stateActive : DocBridge.TSLYamlStream start active blockPos closed opened [] :=
    ⟨state.stream,by rw [activeTokens]; exact (preprocess_goOut walk).trans state.events⟩
  have context : ∀ ending events, TCompactMap question.col question ending events →
      TLYamlStream start ending (prior ++ events) := fun ending events body => source.trace ending events (widths.symm ▸ body)
  have floor : IndentFloor after (question.col+1) := by
    refine ⟨(scanKey_needIndentCheck activeBlock raw).trans activeNic,?_⟩
    have bound := scanKey_col_le_currentIndent activeBlock raw
    have column := activeCorr.col_eq
    unfold minContentIndentOf
    omega
  have next := dispatchBlock_question_next activeBlock peek dispatch
  have newFrame := mapQuestionFrame_of_step stateActive activeCorr peek activeBlock activeSlots activeBase
    (Int.le_of_eq activeCurrent) dispatch context (TStar.nil _) (by simpa using coupled) floor next
  obtain ⟨value,token,valueCorr,valueState,valuePending⟩ := question_step_from_history
    stateActive activeCorr peek dispatch context (TStar.nil _) (by simpa using coupled) floor next
  exact ⟨⟨newFrame,family.surface,question,value,level,(by simp only [noPush,activeRows,arrays]; exact top),
    widths.symm,token,valueCorr,source.surface,source.surface.question mapping (GStar.nil _) token,
    source.trace,TStar.nil _,blockPos,closed,opened,valueState,valuePending,coupled⟩,
    family,next,scanKey_offerPred raw,(scanKey_needIndentCheck activeBlock raw).trans activeNic⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
