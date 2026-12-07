import ActualProperBlockLeaf
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Same original mapping question/slot/actual row after its proper silent
key reader. Current cursor,completed key and live park stay explicitly linked. -/
structure MappingKeyTraceAt (start : SurfPos) (live : List Event) (sc : ScannerState)
    (first slot : SurfPos) (child : Fin sc.indents.size) (gram scan : SurfPos) : Prop where
  top : child.val = sc.indents.size-1
  column : first.col = width sc child
  mapping : sc.indents[child].isSequence = false
  token : GLit '?' first slot
  source : MapSourcePair start first live sc child
  retained : MapTraceRetain start first live sc child
  corr : ScannerSurfCorr sc scan
  whites : GStar SSWhite gram scan
  keyS : ∀ mid, SSLComments gram mid → SBlockIndented (width sc child) .blockOut slot mid
  keyT : ∀ mid, SSLComments gram mid → TBlockIndented (width sc child) .blockOut slot mid []
  sources : MappingSourcePairs start sc
  state : ∃ block closed opened, DocBridge.TSLYamlStream start sc block closed opened [] ∧
    TPendingNode start sc false block scan closed opened [] ∧ closed++opened=live

/-- Actual completed key supplies ALL current original paired owners,
including its NEW own mark,from its produced source/recursive retention. -/
lemma MappingKeyTraceAt.owner_family {start first slot gram scan : SurfPos} {live : List Event}
    {sc : ScannerState} {child : Fin sc.indents.size}
    (current : MappingKeyTraceAt start live sc first slot child gram scan) (bundle : ScanBundle sc) :
    CompletedOwnerFamily start live sc := by
  have retained := MapTraceRetain.question current.source current.retained current.mapping current.token
  have owners := retained gram sc [] (fun _ member _ => member) (fun mid comments => by
    constructor
    · simpa only [Fill,current.mapping,Bool.false_eq_true,↓reduceIte] using current.keyS mid comments
    · simpa only [TraceFill,current.mapping,Bool.false_eq_true,↓reduceIte] using current.keyT mid comments)
  obtain ⟨block,closed,opened,state,_,coupled⟩ := current.state
  refine ⟨⟨gram,scan,current.corr,current.whites,?_⟩,block,closed,opened,state,coupled⟩
  intro column member
  simpa only [List.append_nil] using owners column member (marked_le_top_row bundle.mono current.top column member)

/-- Completed mapping KEY plus SAME original outer sequence root and both
OPEN whole-map→outer routes. No after owner or closing of an outer tail. -/
structure OriginalSequenceMapKeyCompleted (start : SurfPos) (prior events : List Event)
    (sc : ScannerState) (root : Fin sc.indents.size) (rootSlot : SurfPos) : Prop where
  original : SeqSlotPair start rootSlot prior sc root
  retained : SeqTraceRetain start rootSlot prior sc root
  focus : ∃ (first slot : SurfPos) (child : Fin sc.indents.size) (gram scan : SurfPos),
    root.val < child.val ∧ MappingKeyTraceAt start (prior++events) sc first slot child gram scan ∧
    (∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc root ∨ column = width sc child) ∧
    (∀ level : Fin sc.indents.size, root.val < level.val → level.val < child.val → sc.indents[level].isSequence = true) ∧
    (∀ ending, SCompactMap (width sc child) first ending →
      KeyFrames (SeqFill sc root rootSlot) (sequenceFramePath sc root).tail ending) ∧
    (∀ ending actual, TCompactMap (width sc child) first ending actual →
      TResumeFrames (TraceSeqFill sc root rootSlot) (sequenceFramePath sc root).tail ending (events++actual))

lemma OriginalSequenceMapKeyCompleted.owner_family {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceMapKeyCompleted start prior events sc root rootSlot) (bundle : ScanBundle sc) :
    CompletedOwnerFamily start (prior++events) sc := by
  obtain ⟨_,_,_,_,_,_,key,_,_,_,_⟩ := current.focus
  exact key.owner_family bundle

/-- Actual proper plain/quoted KEY reader preserves indexed original map
and outer sequence focus,without caller key grammar,owner,after row or route. -/
lemma OriginalSequenceMapPending.actual_key {start rootSlot : SurfPos} {prior events : List Event}
    {before prep after : ScannerState} {root : Fin before.indents.size} {ch : Char}
    (current : OriginalSequenceMapPending start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch))) (block : prep.inFlow = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col:Int)) :
    ∃ returned : Fin after.indents.size, returned.val = root.val ∧
      OriginalSequenceMapKeyCompleted start prior events after returned rootSlot := by
  obtain ⟨first,child,rootBelow,question,marks,outer,routeS,routeT⟩ := current.focus
  obtain ⟨entry,token,corr,source,retained⟩ := question.origin
  have column : entry.col = width before child+1 := by
    have literalColumn : entry.col = first.col+1 := by cases token; rfl
    rw [question.column] at literalColumn
    exact literalColumn
  have currentIndent : before.currentIndent = before.indents[child].column := by
    have last := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
    change before.currentIndent = before.indents[child.val].column
    simpa only [question.top] using last
  have nonnegative := source.surface.nonnegative
  have positive : 0 < prep.col := by rw [currentIndent] at proper; omega
  have notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false := by
    intro atZero
    have activeCol : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = prep.col := by split <;> rfl
    rw [activeCol] at atZero
    omega
  obtain ⟨gram,scan,atScan,whites,rows,cover,silent,offset,keyT,keyS⟩ :=
    actual_proper_block_leaf .blockOut bundle corr question.top column nonnegative question.phase.next
      question.phase.nic question.phase.offer walk block notDoc amp alias tag literal folded step proper
  let returned : Fin after.indents.size := ⟨root.val,by rw [rows]; exact root.isLt⟩
  let actual : Fin after.indents.size := ⟨child.val,by rw [rows]; exact child.isLt⟩
  have rootRow : after.indents[returned] = before.indents[root] := by simp only [rows]; rfl
  have childRow : after.indents[actual] = before.indents[child] := by simp only [rows]; rfl
  have rootWidths : width after returned = width before root := by simp only [width,rootRow]
  have childWidths : width after actual = width before child := by simp only [width,childRow]
  have topAfter : actual.val = after.indents.size-1 := by change child.val = after.indents.size-1; simpa only [rows] using question.top
  have mapping : after.indents[actual].isSequence = false := by
    rw [childRow]
    exact question_frame_kind question.phase.produced.1 question.top
  have childSource := source.reindex childRow (fun c member _ => cover c member)
  have retainedRestricted := retained.restrict (after := after) (fun c member _ => cover c member)
  have childRetained : MapTraceRetain start first (prior++events) after actual := by
    simpa only [MapTraceRetain,childWidths] using retainedRestricted
  have actualKeyT : ∀ mid, SSLComments gram mid → TBlockIndented (width after actual) .blockOut entry mid [] := by
    intro mid comments
    rw [childWidths]
    exact keyT mid comments
  have actualKeyS : ∀ mid, SSLComments gram mid → SBlockIndented (width after actual) .blockOut entry mid := by
    intro mid comments
    rw [childWidths]
    exact keyS mid comments
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,blockPos,closed,opened,state,_,coupled⟩ := question.phase.produced
  have afterState : DocBridge.TSLYamlStream start after blockPos closed opened [] := ⟨state.stream,silent.trans state.events⟩
  have closable : ∀ mid, SSLComments gram mid → TLYamlStream start mid (closed++opened) := by
    intro mid comments
    have body : TCompactMap (width after actual) first mid [] := by
      simpa only [List.append_nil] using TCompactMap.mk (width after actual) first mid mid [] []
        (.explicitEmpty _ _ _ _ _ token (actualKeyT mid comments)) (.nil _ _)
    simpa only [List.append_nil,coupled] using childSource.trace mid [] body
  have afterPending : TPendingNode start after false blockPos scan closed opened [] :=
    .pendingContent blockPos scan gram closed opened closable whites offset
  have key : MappingKeyTraceAt start (prior++events) after first entry actual gram scan :=
    ⟨topAfter,(by rw [childWidths]; exact question.column),mapping,token,childSource,childRetained,
      atScan,whites,actualKeyS,actualKeyT,question.phase.sources.restrict (RowsFrom.of_eq rows) cover,
      blockPos,closed,opened,afterState,afterPending,coupled⟩
  have path := congrArg List.tail (sequenceFramePath_reindex rows (show returned.val = root.val from rfl) rootRow)
  have surfaceTarget : SeqFill after returned rootSlot = SeqFill before root rootSlot := by funext ending; simp only [SeqFill,rootWidths]
  have traceTarget : TraceSeqFill after returned rootSlot = TraceSeqFill before root rootSlot := by funext ending actual; simp only [TraceSeqFill,rootWidths]
  refine ⟨returned,rfl,current.original.reindex rootRow (fun c member _ => cover c member),
    current.retained.reindex rootRow (fun c member _ => cover c member),first,entry,actual,gram,scan,rootBelow,key,?_,?_,?_,?_⟩
  · intro c member
    simpa only [rootWidths,childWidths] using marks c (cover c member)
  · intro level above below
    let former : Fin before.indents.size := ⟨level.val,by have := level.isLt; simpa only [rows] using this⟩
    have sameRow : after.indents[level] = before.indents[former] := by simp only [rows]; rfl
    rw [sameRow]
    exact outer former above below
  · intro ending body
    rw [surfaceTarget,path]
    exact routeS ending (childWidths ▸ body)
  · intro ending actual body
    rw [traceTarget,path]
    exact routeT ending actual (childWidths ▸ body)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
