import FrozenOriginalSequence
import OriginalSequenceImplicitRead
import FlowOpenFromSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.TabIndentBridge L4YAML.Proofs.CursorSpan
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The actual proper opening pays separation from the pending sequence
slot. A caller does not provide separation or a universal under-run ban. -/
lemma proper_sequence_flow_separation {before prep : ScannerState} {slot opening : SurfPos}
    {parent : Fin before.indents.size} {ch : Char}
    (bundle : ScanBundle before) (corr : ScannerSurfCorr before slot)
    (top : parent.val=before.indents.size-1) (column : slot.col=width before parent+1)
    (nonnegative : 0≤before.indents[parent].column)
    (next : NextIsSep before) (nic : before.needIndentCheck=false)
    (walk : scanNextToken_preprocess before=.ok (some (prep,ch))) (prepared : ScannerSurfCorr prep opening)
    (bracket : ch='[' ∨ ch='{') (proper : before.currentIndent<(prep.col:Int)) :
    SSeparate (width before parent+1) .flowOut slot opening := by
  have current : before.currentIndent=before.indents[parent].column := by
    change before.currentIndent=before.indents[parent.val].column
    simpa only [top] using L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
  have floor : IndentFloor before (width before parent+1) := by
    refine ⟨nic,?_⟩
    unfold minContentIndentOf width
    rw [current]
    omega
  have widthCurrent : before.currentIndent=(width before parent:Int) := by unfold width; omega
  obtain ⟨actual,atActual,separated⟩ := preprocess_some_separate_at_floor (width before parent+1)
    before slot prep ch floor corr walk (.nil _) (fun _ _ => next.gate)
  have same : actual=opening := ScannerSurfCorr_unique atActual prepared
  subst actual
  rcases separated with separated | under
  · exact resolve_eps_of_next next corr prepared (preprocess_some_peek walk) bracket separated.1
  · obtain ⟨line,_,zero,under,tabFacts,_⟩ := under
    obtain ⟨j,sx,short,indent,_,endingOrTab⟩ := under
    rcases endingOrTab with ending | tab
    · have col := L4YAML.Proofs.LandingTab.SIndent_col' indent
      rw [ending,zero] at col
      have actualCol := prepared.col_eq
      omega
    · exact (flowOpen_underRunTab_refuted floor tabFacts
        (by intro same; have := congrArg SurfPos.col same; omega) zero short indent tab bracket walk).elim

/-- The real flow open PRODUCES one original frozen root and the SAME
current-row hole matched to actual flow syntax/events. Its assurance prefix
is BEFORE reading this key;FlowAt accumulates the new key events separately.
No caller after-owner,source,opening,layout,route or under-run exclusion. -/
lemma OriginalSequencePending.actual_flow_source {start rootSlot : SurfPos} {prior events : List Event}
    {before prep after : ScannerState} {root : Fin before.indents.size} {ch : Char}
    (current : OriginalSequencePending start prior events before root rootSlot)
    (surface : SDepth0 start before) (bundle : ScanBundle before) (zero : before.flowLevel=0)
    (walk : scanNextToken_preprocess before=.ok (some (prep,ch)))
    (raw : scanNextToken_dispatchFlowIndicators
      (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep) ch=.ok (some after))
    (actual : scanNextToken before=.ok (some after)) (positive : 1≤after.flowLevel)
    (proper : before.currentIndent<(prep.col:Int)) :
    ∃ returned : Fin after.indents.size,returned.val=root.val ∧
      FrozenOriginalSequence start rootSlot prior events after returned ∧
      ∃ (slot opening : SurfPos) (parent : Fin after.indents.size),
        parent.val=after.indents.size-1 ∧ slot.col=width after parent+1 ∧
        SeqSlotPair start slot (prior++events) after parent ∧ SeqTraceRetain start slot (prior++events) after parent ∧
        ScalarKeyLayout slot opening ∧ SSeparate (width after parent+1) .flowOut slot opening ∧
        FlowAt start opening (width after parent+1) (prior++events) after ∧
        (∀ ending,SBlockIndented (width after parent) .blockIn slot ending →
          KeyFrames (SeqFill after returned rootSlot) (sequenceFramePath after returned) ending) ∧
        (∀ ending future,TBlockIndented (width after parent) .blockIn slot ending future →
          TResumeFrames (TraceSeqFill after returned rootSlot) (sequenceFramePath after returned) ending (events++future)) := by
  obtain ⟨slot,parent,top,column,corr,source,retained⟩ := current.original_source bundle
  obtain ⟨other,otherParent,blockPos,closed,opened,otherTop,_,otherCorr,state,_,coupled,holeS,holeT⟩ := current.route
  have sameSlot : other=slot := ScannerSurfCorr_unique otherCorr corr
  have sameParent : otherParent=parent := Fin.ext (otherTop.trans top.symm)
  subst other
  subst otherParent
  obtain ⟨opening,prepared⟩ := scanNextToken_preprocess_corr before slot corr prep ch walk
  have physical := open_step_bracket actual zero positive
  have bracket := physical.2 prep ch walk
  have separation := proper_sequence_flow_separation bundle corr top column source.surface.nonnegative
    current.next current.nic walk prepared bracket proper
  have prepRows := preprocess_indents_at_or_right walk (Int.le_of_lt proper)
  let active := if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep
  have activeRows : active.indents=prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys=prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeInput : active.input=prep.input := by dsimp [active]; split <;> rfl
  have rawRows : after.indents=prep.indents :=
    (L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents raw).trans activeRows
  have rawMarks : after.pendingKeys=prep.pendingKeys :=
    (L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys raw).trans activeMarks
  have rows : after.indents=before.indents := rawRows.trans prepRows
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have atPrep : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,rawRows,rawMarks] using member
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem atPrep
  have input : after.input=before.input := (dispatchFlow_motion raw).1.symm.trans (activeInput.trans (preprocess_input walk))
  obtain ⟨returned,index,frozen⟩ := (current.freeze bundle).restrict rows cover input
  let actualParent : Fin after.indents.size := ⟨parent.val,by rw [rows]; exact parent.isLt⟩
  have parentRow : after.indents[actualParent]=before.indents[parent] := by simp only [rows]; rfl
  have parentWidth : width after actualParent=width before parent := by simp only [width,parentRow]
  have rootFound : after.indents[returned.val]?=some before.indents[root] := by rw [index,rows]; exact Array.getElem?_eq_getElem root.isLt
  rw [Array.getElem?_eq_getElem returned.isLt] at rootFound
  have rootRow : after.indents[returned]=before.indents[root] := Option.some.inj rootFound
  have rootWidth : width after returned=width before root := by simp only [width,rootRow]
  have currentIndent : before.currentIndent=before.indents[parent].column := by
    change before.currentIndent=before.indents[parent.val].column
    simpa only [top] using L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
  have floor : width before parent+1≤minContentIndentOf after := by
    unfold minContentIndentOf
    rw [currentIndent_of_indents_eq rows,currentIndent]
    have nonnegative := source.surface.nonnegative
    unfold width
    omega
  have route : FlowRoute start opening (width before parent+1) (prior++events) := by
    intro ending actualEvents content final comments
    have item : TBlockIndented (width before parent) .blockIn slot final actualEvents :=
      .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ separation (.content _ _ _ _ _ content) comments)
    have paid := current.original.trace final (events++actualEvents) (holeT final actualEvents item).close
    simpa only [List.append_assoc] using paid
  have preparedEvents : goOut prep.tokens.toList []=(prior++events,[]) := by
    simpa only [coupled] using (preprocess_goOut walk).trans state.events
  have aligned := FlowAt.open_from_route actual zero positive walk prepared preparedEvents surface physical.1 bundle
    state.stream coupled route floor
  have path := sequenceFramePath_reindex rows index rootRow
  have targetS : SeqFill after returned rootSlot=SeqFill before root rootSlot := by funext ending; simp only [SeqFill,rootWidth]
  have targetT : TraceSeqFill after returned rootSlot=TraceSeqFill before root rootSlot := by funext ending actualEvents; simp only [TraceSeqFill,rootWidth]
  refine ⟨returned,index,frozen,slot,opening,actualParent,?_,?_,
    source.reindex parentRow (fun c member _ => cover c member),retained.reindex parentRow (fun c member _ => cover c member),
    actual_scalar_key_layout corr current.next walk prepared,?_,?_,?_,?_⟩
  · change parent.val=after.indents.size-1
    simpa only [rows] using top
  · rw [parentWidth]
    exact column
  · rw [parentWidth]
    exact separation
  · rw [parentWidth]
    exact aligned
  · intro ending item
    rw [targetS,path]
    exact holeS ending (parentWidth ▸ item)
  · intro ending future item
    rw [targetT,path]
    exact holeT ending future (parentWidth ▸ item)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
