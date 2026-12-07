import OriginalSequenceMapValue
import SequenceContinueLayout
import PreprocessEnclosingRow
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackCover L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The actual dedented dash closes the completed mapping tail and any
removed inner sequence tails,then resumes the SAME original outer sequence.
The landing is a BEFORE row strictly below the mapping;after rows,frame
pop,ownership and live park are all produced. -/
lemma OriginalSequenceMapCompleted.actual_dash {start rootSlot : SurfPos} {prior events : List Event}
    {before prep after : ScannerState} {root landing : Fin before.indents.size}
    (current : OriginalSequenceMapCompleted start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'-')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '-' = .ok (some after))
    (next : NextIsSep before) (nic : before.needIndentCheck = false) (real : LastTokenReal before.tokens)
    (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (aboveRoot : root.val ≤ landing.val) (belowMap : landing.val < before.indents.size-1)
    (column : before.indents[landing].column = (prep.col:Int)) :
    ∃ returned : Fin after.indents.size, returned.val = root.val ∧
      OriginalSequencePending start prior events after returned rootSlot := by
  obtain ⟨gram,scan,blockPos,closed,opened,corr,whites,state,_,coupled,surface,trace⟩ := current.route
  obtain ⟨dash,prepared⟩ := scanNextToken_preprocess_corr before scan corr prep '-' walk
  obtain ⟨line,comments,_,indent⟩ := actual_sequence_continuation_layout corr whites next nic real later walk prepared block dispatch
  obtain ⟨atPrep,indexPrep,landingRow,prepTop⟩ :=
    preprocess_original_top landing bundle corr whites next nic real later nonzero walk block column
  have lower : before.indents[root].column ≤ (prep.col:Int) := by
    calc
      before.indents[root].column ≤ before.indents[landing].column := bundle.mono.le_last landing.val landing.isLt root.val root.isLt aboveRoot
      _ = (prep.col:Int) := column
  have rootFound := preprocess_original_row walk (Array.getElem?_eq_getElem root.isLt) lower
  let rootAtPrep : Fin prep.indents.size := ⟨root.val,(Array.getElem?_eq_some_iff.mp rootFound).1⟩
  have originalAtPrep : prep.indents[rootAtPrep] = before.indents[root] := by
    rw [Array.getElem?_eq_getElem rootAtPrep.isLt] at rootFound
    exact Option.some.inj rootFound
  have prepCurrent : prep.currentIndent = (prep.col:Int) := by
    have atLast := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last
      (L4YAML.Proofs.IndentStackBase.preprocess_base walk bundle.base).size_pos
    have topRow : prep.currentIndent = prep.indents[atPrep].column := by
      change prep.currentIndent = prep.indents[atPrep.val].column
      simpa only [prepTop] using atLast
    rw [topRow,landingRow,column]
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens = prep.tokens := by dsimp [active]; split <;> rfl
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have activeCurrent : active.currentIndent = (active.col:Int) := by rw [currentIndent_of_indents_eq activeRows,activeCol]; exact prepCurrent
  have raw : scanBlockEntry active = .ok after := (dispatchBlockIndicators_dash_scan dispatch).2
  have afterRows : after.indents = prep.indents := by
    rw [scanBlockEntry_indents activeBlock raw]
    unfold pushSequenceIndent
    rw [ite_eq_right (by omega)]
    exact activeRows
  let returned : Fin after.indents.size := ⟨root.val,by rw [afterRows]; exact rootAtPrep.isLt⟩
  have rootRow : after.indents[returned] = before.indents[root] := by
    have same : after.indents[returned] = prep.indents[rootAtPrep] := by simp only [afterRows]; rfl
    exact same.trans originalAtPrep
  have rootWidths : width after returned = width before root := by simp only [width,rootRow]
  let level : Fin after.indents.size := ⟨atPrep.val,by rw [afterRows]; exact atPrep.isLt⟩
  have top : level.val = after.indents.size-1 := by change atPrep.val = after.indents.size-1; simpa only [afterRows] using prepTop
  have landingAfter : after.indents[level] = before.indents[landing] := by
    have same : after.indents[level] = prep.indents[atPrep] := by simp only [afterRows]; rfl
    exact same.trans landingRow
  have atColumn : width after level = prep.col := by simp only [width,landingAfter,column,Int.toNat_natCast]
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by dsimp [active]; split <;> exact sound.slots
  have coverPrep : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
    intro c member
    have actual := (L4YAML.Proofs.RegisterWitness.scanBlockEntry_markedCols activeBlock raw
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active) activeSlots).mem member
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using actual
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem (coverPrep c member)
  have rowOrigin : RowsFrom after before := (RowsFrom.of_eq afterRows).trans (preprocess_rows walk)
  have higher : ∀ higher : Fin after.indents.size, returned.val < higher.val → after.indents[higher].isSequence = true := by
    intro higher above
    have old := rowOrigin higher.val after.indents[higher] (Array.getElem?_eq_getElem higher.isLt)
    let former : Fin before.indents.size := ⟨higher.val,(Array.getElem?_eq_some_iff.mp old).1⟩
    rw [Array.getElem?_eq_getElem former.isLt] at old
    have row : after.indents[higher] = before.indents[former] := (Option.some.inj old).symm
    rw [row]
    have belowLanding : former.val ≤ landing.val := by
      have inBounds := higher.isLt
      have sizes := congrArg Array.size afterRows
      change higher.val ≤ landing.val
      omega
    exact current.outer former above (Nat.lt_of_le_of_lt belowLanding belowMap)
  obtain ⟨removed,arraysPrefix⟩ := rowOrigin.prefix
  have pathPrefix := sequenceFramePath_prefix arraysPrefix (show returned.val = root.val from rfl) rootRow
  obtain ⟨outer,pathHead⟩ := sequenceFramePath_head top (higher level)
  have original := current.original.reindex rootRow (fun c member _ => cover c member)
  have retained := current.retained.reindex rootRow (fun c member _ => cover c member)
  have surfaceTarget : SeqFill after returned rootSlot = SeqFill before root rootSlot := by funext ending; simp only [SeqFill,rootWidths]
  have traceTarget : TraceSeqFill after returned rootSlot = TraceSeqFill before root rootSlot := by funext ending actual; simp only [TraceSeqFill,rootWidths]
  have sourceS := surface line comments
  have sourceT := trace line comments
  rw [pathPrefix] at sourceS sourceT
  have poppedS := KeyFrames.pop ((removed.map rowFrame).reverse) sourceS
  have poppedT := TResumeFrames.pop ((removed.map rowFrame).reverse) sourceT
  have activeCorr : ScannerSurfCorr active dash := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some '-' := by
    have actual := preprocess_some_peek walk
    dsimp [active]; split <;> exact actual
  obtain ⟨slot,token,safe,atSlot⟩ := dispatchBlockEntry_full_prod active dash activeCorr peek dispatch
  have indentation : SIndent (width after level) line dash := by simpa only [atColumn,prepared.col_eq] using indent
  have routeS : ∀ ending, SBlockIndented (width after level) .blockIn slot ending →
      KeyFrames (SeqFill after returned rootSlot) (sequenceFramePath after returned) ending := by
    intro ending item
    rw [surfaceTarget]
    have actual := poppedS
    rw [pathHead] at actual
    have paid := actual.seqNext indentation token safe item
    rw [← pathHead] at paid
    exact paid
  have routeT : ∀ ending actual, TBlockIndented (width after level) .blockIn slot ending actual →
      TResumeFrames (TraceSeqFill after returned rootSlot) (sequenceFramePath after returned) ending (events++actual) := by
    intro ending actual item
    rw [traceTarget]
    have frames := poppedT
    rw [pathHead] at frames
    have paid := frames.seqNext indentation token safe item
    rw [← pathHead] at paid
    exact paid
  have stateActive : DocBridge.TSLYamlStream start active blockPos closed opened [] :=
    ⟨state.stream,by rw [activeTokens]; exact (preprocess_goOut walk).trans state.events⟩
  have closing : ∀ actualSlot ending actual, GLit '-' dash actualSlot → GNot SNsChar actualSlot →
      TBlockIndented (width after level) .blockIn actualSlot ending actual → TLYamlStream start ending (closed++opened++actual) := by
    intro actualSlot ending actual actualToken _ item
    have same : actualSlot = slot := by cases actualToken; cases token; rfl
    subst actualSlot
    have paid := original.trace ending (events++actual) (routeT ending actual item).close
    simpa only [coupled,List.append_assoc] using paid
  have activeNic : active.needIndentCheck = false := by
    have actual := preprocess_nic_false_of_noflow before prep '-' walk block
    dsimp [active]; split <;> exact actual
  have afterNic : after.needIndentCheck = false := (scanBlockEntry_needIndentCheck activeBlock raw).trans activeNic
  have floor : IndentFloor after (width after level+1) := by
    refine ⟨afterNic,?_⟩
    unfold minContentIndentOf
    rw [currentIndent_of_indents_eq afterRows,atColumn,prepCurrent]
    omega
  have afterNext := dispatchBlock_dash_next activeBlock peek dispatch
  obtain ⟨actualSlot,_,_,actualCorr,afterState,afterPending⟩ := TPendingNode.dash_step stateActive activeCorr peek dispatch closing floor afterNext
  have sameSlot : actualSlot = slot := ScannerSurfCorr_unique actualCorr atSlot
  subst actualSlot
  have slotColumn : slot.col = width after level+1 := by
    have literal : slot.col = dash.col+1 := by cases token; rfl
    rw [prepared.col_eq] at literal
    omega
  refine ⟨returned,rfl,original,retained,?_,higher,
    (current.sources.preprocess walk).restrict (RowsFrom.of_eq afterRows) coverPrep,
    afterNext,scanBlockEntry_offerPred raw,afterNic,
    slot,level,blockPos,closed,opened,top,slotColumn,atSlot,afterState,afterPending,coupled,routeS,routeT⟩
  intro column member
  simpa only [rootWidths] using current.marks column (cover column member)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
