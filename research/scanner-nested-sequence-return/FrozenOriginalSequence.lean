import OriginalSequencePending
import FrozenOriginalFlow
import FlowPathSpan
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.TabIndentBridge
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The original root and OPEN item hole before a flow key. Its assurance
prefix is BEFORE the key's new events. All rows/marks/source positions
remain current projections;no old scanner or second stack is retained.
The changing flow cursor,event delta and live park belong to FlowAt. -/
structure FrozenOriginalSequence (start rootSlot : SurfPos) (prior events : List Event)
    (sc : ScannerState) (root : Fin sc.indents.size) : Prop where
  original : SeqSlotPair start rootSlot prior sc root
  retained : SeqTraceRetain start rootSlot prior sc root
  marks : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,column≤width sc root
  higher : ∀ level : Fin sc.indents.size,root.val<level.val → sc.indents[level].isSequence=true
  sources : MappingSourcePairs start sc
  focus : ∃ (slot : SurfPos) (parent : Fin sc.indents.size),
    parent.val=sc.indents.size-1 ∧ slot.col=width sc parent+1 ∧
    SeqSlotPair start slot (prior++events) sc parent ∧ SeqTraceRetain start slot (prior++events) sc parent ∧
    slot.chars <:+ sc.input.toList ∧
    (∀ ending,SBlockIndented (width sc parent) .blockIn slot ending →
      KeyFrames (SeqFill sc root rootSlot) (sequenceFramePath sc root) ending) ∧
    (∀ ending actual,TBlockIndented (width sc parent) .blockIn slot ending actual →
      TResumeFrames (TraceSeqFill sc root rootSlot) (sequenceFramePath sc root) ending (events++actual))

/-- Freeze is PRODUCED from the same current pending certificate. In
particular,both current-row sources and both original open routes agree. -/
lemma OriginalSequencePending.freeze {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequencePending start prior events sc root rootSlot) (bundle : ScanBundle sc) :
    FrozenOriginalSequence start rootSlot prior events sc root := by
  obtain ⟨slot,parent,top,column,corr,source,retained⟩ := current.original_source bundle
  obtain ⟨other,otherParent,_,_,_,otherTop,_,otherCorr,_,_,_,routeS,routeT⟩ := current.route
  have sameSlot : other=slot := ScannerSurfCorr_unique otherCorr corr
  have sameParent : otherParent=parent := Fin.ext (otherTop.trans top.symm)
  subst other
  subst otherParent
  exact ⟨current.original,current.retained,current.marks,current.higher,current.sources,
    slot,parent,top,column,source,retained,corr_chars_suffix corr,routeS,routeT⟩

/-- Transport freezes only the original rows/marks/source and open hole.
The actual flow grammar and event accumulator are NOT reset or copied. -/
lemma FrozenOriginalSequence.restrict {start rootSlot : SurfPos} {prior events : List Event}
    {before after : ScannerState} {root : Fin before.indents.size}
    (current : FrozenOriginalSequence start rootSlot prior events before root)
    (rows : after.indents=before.indents)
    (cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,c ∈ L4YAML.Proofs.RegisterWitness.markedCols before)
    (input : after.input=before.input) :
    ∃ returned : Fin after.indents.size,returned.val=root.val ∧
      FrozenOriginalSequence start rootSlot prior events after returned := by
  obtain ⟨slot,parent,top,column,source,retained,located,routeS,routeT⟩ := current.focus
  let returned : Fin after.indents.size := ⟨root.val,by rw [rows]; exact root.isLt⟩
  let actualParent : Fin after.indents.size := ⟨parent.val,by rw [rows]; exact parent.isLt⟩
  have rootRow : after.indents[returned]=before.indents[root] := by simp only [rows]; rfl
  have parentRow : after.indents[actualParent]=before.indents[parent] := by simp only [rows]; rfl
  have rootWidth : width after returned=width before root := by simp only [width,rootRow]
  have parentWidth : width after actualParent=width before parent := by simp only [width,parentRow]
  have path := sequenceFramePath_reindex rows (show returned.val=root.val from rfl) rootRow
  have targetS : SeqFill after returned rootSlot=SeqFill before root rootSlot := by funext ending; simp only [SeqFill,rootWidth]
  have targetT : TraceSeqFill after returned rootSlot=TraceSeqFill before root rootSlot := by funext ending actual; simp only [TraceSeqFill,rootWidth]
  refine ⟨returned,rfl,current.original.reindex rootRow (fun c member _ => cover c member),
    current.retained.reindex rootRow (fun c member _ => cover c member),?_,?_,
    MappingSourcePairs.restrict current.sources (RowsFrom.of_eq rows) cover,
    slot,actualParent,?_,?_,source.reindex parentRow (fun c member _ => cover c member),
    retained.reindex parentRow (fun c member _ => cover c member),?_,?_,?_⟩
  · intro c member
    rw [rootWidth]
    exact current.marks c (cover c member)
  · intro level above
    let former : Fin before.indents.size := ⟨level.val,by have := level.isLt; simpa only [rows] using this⟩
    have row : after.indents[level]=before.indents[former] := by simp only [rows]; rfl
    rw [row]
    exact current.higher former above
  · change parent.val=after.indents.size-1
    simpa only [rows] using top
  · rw [parentWidth]
    exact column
  · rw [input]
    exact located
  · intro ending item
    rw [targetS,path]
    exact routeS ending (parentWidth ▸ item)
  · intro ending actual item
    rw [targetT,path]
    exact routeT ending actual (parentWidth ▸ item)

/-- Exact rows/marks transport is the special case of physical mark restriction. -/
lemma FrozenOriginalSequence.transport {start rootSlot : SurfPos} {prior events : List Event}
    {before after : ScannerState} {root : Fin before.indents.size}
    (current : FrozenOriginalSequence start rootSlot prior events before root)
    (rows : after.indents=before.indents) (marks : after.pendingKeys=before.pendingKeys)
    (input : after.input=before.input) :
    ∃ returned : Fin after.indents.size,returned.val=root.val ∧
      FrozenOriginalSequence start rootSlot prior events after returned := by
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,rows,marks]
      using (fun (c : Nat) (member : c ∈ L4YAML.Proofs.RegisterWitness.markedCols before) => member)
  exact FrozenOriginalSequence.restrict (after:=after) current rows cover input

/-- Every actual positive-depth scanner step,including the final close,
keeps the SAME original hole. Actual event changes remain with FlowAt. -/
lemma FrozenOriginalSequence.flow_step {start rootSlot : SurfPos} {prior events : List Event}
    {before after : ScannerState} {root : Fin before.indents.size}
    (current : FrozenOriginalSequence start rootSlot prior events before root)
    (positive : 1≤before.flowLevel) (directives : before.allowDirectives=false)
    (step : scanNextToken before=.ok (some after)) :
    ∃ returned : Fin after.indents.size,returned.val=root.val ∧
      FrozenOriginalSequence start rootSlot prior events after returned := by
  have flow := inFlow_of_flowLevel_eq (show before.flowLevel=(before.flowLevel-1)+1 by omega)
  have motion := L4YAML.Proofs.CursorSpan.scanNextToken_runtime_motion_inFlow flow directives step
  exact current.transport
    (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after flow step)
    (flow_step_pendingKeys before after flow step) motion.1.1.symm

/-- Arbitrary actual first-close paths preserve one original hole,including
nested/event-bearing content. Prefix events are deliberately not reset. -/
lemma FrozenOriginalSequence.flow_path {start rootSlot : SurfPos} {prior events : List Event}
    {before after : ScannerState} {root : Fin before.indents.size}
    (current : FrozenOriginalSequence start rootSlot prior events before root)
    (positive : 1≤before.flowLevel) (directives : before.allowDirectives=false)
    (path : FlowClosePath before after) :
    ∃ returned : Fin after.indents.size,returned.val=root.val ∧
      FrozenOriginalSequence start rootSlot prior events after returned := by
  obtain ⟨rows,marks⟩ := flow_close_original_rows positive path
  exact current.transport rows marks (FlowClosePath.source_motion path positive directives).1.symm

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
