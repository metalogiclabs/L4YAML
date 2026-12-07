import OriginalSequencePending
import ActualSequenceLeafAt
import CompletedOwnerFamily
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackCover
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Completed face of the SAME original-root/frame invariant. Every future
mixed-frame tail remains open;only the current actual item is completed. -/
structure OriginalSequenceCompleted (start : SurfPos) (prior events : List Event)
    (sc : ScannerState) (root : Fin sc.indents.size) (rootSlot : SurfPos) : Prop where
  original : SeqSlotPair start rootSlot prior sc root
  retained : SeqTraceRetain start rootSlot prior sc root
  marks : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc root
  higher : ∀ level : Fin sc.indents.size, root.val < level.val → sc.indents[level].isSequence = true
  sources : MappingSourcePairs start sc
  route : ∃ (gram scan block : SurfPos) (closed opened : List Event),
    ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
    DocBridge.TSLYamlStream start sc block closed opened [] ∧
    TPendingNode start sc false block scan closed opened [] ∧ closed++opened = prior++events ∧
    (∀ mid, SSLComments gram mid → KeyFrames (SeqFill sc root rootSlot) (sequenceFramePath sc root) mid) ∧
    (∀ mid, SSLComments gram mid → TResumeFrames (TraceSeqFill sc root rootSlot) (sequenceFramePath sc root) mid events)

/-- Actual proper plain/quoted reading produces the completed face at any
finite nesting depth. No completed grammar,after owner/source/path premise. -/
lemma OriginalSequencePending.actual_leaf {start rootSlot : SurfPos} {prior events : List Event}
    {before prep after : ScannerState} {root : Fin before.indents.size} {ch : Char}
    (current : OriginalSequencePending start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch))) (block : prep.inFlow = false)
    (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col:Int)) :
    ∃ returned : Fin after.indents.size, returned.val = root.val ∧ OriginalSequenceCompleted start prior events after returned rootSlot := by
  obtain ⟨slot,level,_,_,_,top,_,corr,_,_,_,surface,trace⟩ := current.route
  have phase := current.trace_origins bundle
  obtain ⟨actual,gram,scan,index,topAfter,_,_,atScan,whites,itemT,itemS,_⟩ :=
    phase.actual_leaf_at bundle corr top walk block notDoc amp alias tag literal folded step proper
  have prepRows := preprocess_indents_at_or_right walk (Int.le_of_lt proper)
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have afterRows := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents step
  have rows : after.indents = before.indents := afterRows.trans (activeRows.trans prepRows)
  let returned : Fin after.indents.size := ⟨root.val,by rw [rows]; exact root.isLt⟩
  have rootRow : after.indents[returned] = before.indents[root] := by simp only [rows]; rfl
  have rootWidths : width after returned = width before root := by simp only [width,rootRow]
  have activeFound : after.indents[actual.val]? = some before.indents[level] := by
    rw [index,rows]
    exact Array.getElem?_eq_getElem level.isLt
  have activeRow : after.indents[actual] = before.indents[level] := by
    rw [Array.getElem?_eq_getElem actual.isLt] at activeFound
    exact Option.some.inj activeFound
  have activeWidths : width after actual = width before level := by simp only [width,activeRow]
  have path := sequenceFramePath_reindex rows (show returned.val = root.val from rfl) rootRow
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have activeMark := (L4YAML.Proofs.RegisterWitness.dispatchContent_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active)).mem member
    have prepMark : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using activeMark
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem prepMark
  have higher : ∀ higher : Fin after.indents.size, returned.val < higher.val → after.indents[higher].isSequence = true := by
    intro higher above
    let former : Fin before.indents.size := ⟨higher.val,by have := higher.isLt; simpa only [rows] using this⟩
    have row : after.indents[higher] = before.indents[former] := by simp only [rows]; rfl
    rw [row]
    exact current.higher former above
  have completed := phase.phase.actual_leaf_live bundle walk block notDoc amp alias tag literal folded step proper
  obtain ⟨_,_,blockPos,_,liveScan,closed,opened,_,_,liveCorr,_,_,_,state,pending,coupled⟩ := completed.active
  have sameScan : liveScan = scan := ScannerSurfCorr_unique liveCorr atScan
  subst liveScan
  have targetS : SeqFill after returned rootSlot = SeqFill before root rootSlot := by
    funext ending
    simp only [SeqFill,rootWidths]
  have targetT : TraceSeqFill after returned rootSlot = TraceSeqFill before root rootSlot := by
    funext ending actual
    simp only [TraceSeqFill,rootWidths]
  refine ⟨returned,rfl,current.original.reindex rootRow (fun c member _ => cover c member),
    current.retained.reindex rootRow (fun c member _ => cover c member),?_,higher,completed.sources,
    gram,scan,blockPos,closed,opened,atScan,whites,state,pending,coupled,?_,?_⟩
  · intro column member
    simpa only [rootWidths] using current.marks column (cover column member)
  · intro mid comments
    rw [targetS,path]
    exact surface mid (activeWidths ▸ itemS mid comments)
  · intro mid comments
    rw [targetT,path]
    simpa only [List.append_nil] using trace mid [] (activeWidths ▸ itemT mid comments)

/-- Every original owner is recovered from the SAME root,not a second
surface owner or a phase-specific caller certificate. -/
lemma OriginalSequenceCompleted.owner_family {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceCompleted start prior events sc root rootSlot) :
    CompletedOwnerFamily start (prior++events) sc := by
  obtain ⟨gram,scan,block,closed,opened,corr,whites,state,_,coupled,surface,trace⟩ := current.route
  have owners := current.retained gram sc events (fun _ member _ => member)
    (fun mid comments => ⟨(surface mid comments).close,(trace mid comments).close⟩)
  exact ⟨⟨gram,scan,corr,whites,fun column member => owners column member (current.marks column member)⟩,
    block,closed,opened,state,coupled⟩

lemma OriginalSequencePending.pending_block_pack {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequencePending start prior events sc root rootSlot) (bundle : ScanBundle sc) :
    ∃ (slot : SurfPos) (level : Fin sc.indents.size),
      ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
        ∀ mid, SBlockIndented (width sc level) .blockIn slot mid →
          ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start column ending :=
  (current.trace_origins bundle).phase.pending_block_pack bundle

/-- The completed consumer's exact arbitrary-tail packet comes from the
SAME root/frame invariant at any depth,without a caller-supplied owner. -/
lemma OriginalSequenceCompleted.pending_content_pack {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceCompleted start prior events sc root rootSlot) :
    ∃ (gram scan : SurfPos) (level : Fin sc.indents.size),
      ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
      ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
        ∀ mid, SSLComments gram mid →
          ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start column ending := by
  obtain ⟨gram,scan,_,_,_,corr,whites,_,_,_,surface,_⟩ := current.route
  have size : 0 < sc.indents.size := by have := root.isLt; omega
  let level : Fin sc.indents.size := ⟨sc.indents.size-1,by omega⟩
  obtain ⟨outer,path⟩ := sequenceFramePath_head (show level.val = sc.indents.size-1 from rfl) (current.higher level)
  refine ⟨gram,scan,level,corr,whites,?_⟩
  intro column member mid comments ending tail
  have frames := surface mid comments
  rw [path] at frames
  cases frames with
  | level _ _ _ _ continuation =>
    have actualTail : (FrameLevel.seq (width sc level)).tail mid ending := by
      simpa only [FrameLevel.tail,FrameLevel.seq,ite_true] using tail
    exact current.original.surface.resume ending (continuation ending actualTail).close
      column member (current.marks column member)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
