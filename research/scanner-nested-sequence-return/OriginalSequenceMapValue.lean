import OriginalSequenceMapKey
import CommonActualColon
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

/-- At its own current row a fresh actual ':' changes no indentation row.
This is produced from scanValue itself,not supplied as an after-state fact. -/
lemma scanValue_rows_at_current {before after : ScannerState}
    (block : before.inFlow = false)
    (fresh : before.simpleKey.possible = true → before.simpleKey.pos.col = before.col)
    (top : before.currentIndent = (before.col:Int)) (step : scanValue before = .ok after) :
    after.indents = before.indents := by
  have clear := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields before
  have current : (scanValueClearKey before).currentIndent = before.currentIndent := currentIndent_of_indents_eq clear.2.1
  have freshClear : (scanValueClearKey before).simpleKey.possible = true →
      (scanValueClearKey before).simpleKey.pos.col = before.col := by
    intro possible
    rcases scanValueClearKey_simpleKey before with same | cleared
    · rw [same] at possible ⊢; exact fresh possible
    · rw [cleared] at possible; cases possible
  have prepared : (scanValuePrepare (scanValueClearKey before)).indents = before.indents := by
    unfold scanValuePrepare
    split
    · rename_i possible
      rw [clear.2.2.1,block]
      simp only [Bool.not_false,ite_true]
      rw [ite_eq_right (by rw [freshClear possible,current,top]; omega)]
      exact clear.2.1
    · split
      · exact clear.2.1
      · rw [clear.2.2.1,block]
        simp only [Bool.not_false,ite_true]
        unfold pushMappingIndent
        rw [ite_eq_right (by rw [clear.1,current,top]; omega)]
        exact clear.2.1
  unfold scanValue at step
  simp only [bind,Except.bind] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  split at step <;> try contradiction
  simp only [Except.ok.injEq] at step
  subst step
  simpa only [ScannerState.emit,ScannerLoopInvariant.advance_indents] using prepared

/-- A genuine mapping row above the original sequence root is the actual
head of its mixed frame path. The rest is the existing open outer path. -/
lemma sequenceFramePath_map_head {sc : ScannerState} {root child : Fin sc.indents.size}
    (below : root.val < child.val) (top : child.val = sc.indents.size-1)
    (mapping : sc.indents[child].isSequence = false) :
    sequenceFramePath sc root = FrameLevel.map (width sc child)::(sequenceFramePath sc root).tail := by
  obtain ⟨rows,row,arrays⟩ := Array.exists_push_of_size_pos (by have := child.isLt; omega : 0 < sc.indents.size)
  have size : sc.indents.size = rows.size+1 := by rw [arrays]; simp
  have index : child.val = rows.size := by omega
  have found : sc.indents[child.val]? = some row := by rw [index,arrays]; simp
  rw [Array.getElem?_eq_getElem child.isLt] at found
  have last : sc.indents[child] = row := Option.some.inj found
  let short : ScannerState := {sc with indents := rows}
  let small : Fin short.indents.size := ⟨root.val,by dsimp [short]; omega⟩
  have bound : root.val < rows.size := by omega
  have kept : sc.indents[root.val]? = some short.indents[small] := by
    exact (congrArg (fun array : Array IndentEntry => array[root.val]?) arrays).trans (Array.getElem?_push_lt bound)
  rw [Array.getElem?_eq_getElem root.isLt] at kept
  have original : sc.indents[root] = short.indents[small] := Option.some.inj kept
  have path := sequenceFramePath_push (before := short) arrays rfl original
  have kind : rowFrame row = FrameLevel.map (width sc child) := by
    rw [last] at mapping
    simp only [rowFrame,mapping,Bool.false_eq_true,ite_false,width,last]
  rw [path,kind]
  rfl

/-- Completed mixed item: the actual top mapping frame stays OPEN. Only
rows strictly between it and the original sequence root are sequence rows.
All ownership marks are again original-root marks after its own ':' paid. -/
structure OriginalSequenceMapCompleted (start : SurfPos) (prior events : List Event)
    (sc : ScannerState) (root : Fin sc.indents.size) (rootSlot : SurfPos) : Prop where
  original : SeqSlotPair start rootSlot prior sc root
  retained : SeqTraceRetain start rootSlot prior sc root
  marks : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, column ≤ width sc root
  outer : ∀ level : Fin sc.indents.size, root.val < level.val → level.val < sc.indents.size-1 → sc.indents[level].isSequence = true
  sources : MappingSourcePairs start sc
  route : ∃ (gram scan block : SurfPos) (closed opened : List Event),
    ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
    DocBridge.TSLYamlStream start sc block closed opened [] ∧
    TPendingNode start sc false block scan closed opened [] ∧ closed++opened = prior++events ∧
    (∀ mid, SSLComments gram mid → KeyFrames (SeqFill sc root rootSlot) (sequenceFramePath sc root) mid) ∧
    (∀ mid, SSLComments gram mid → TResumeFrames (TraceSeqFill sc root rootSlot) (sequenceFramePath sc root) mid events)

/-- Actual own-column ':' and proper value reading complete the same
mapping entry while retaining BOTH open outer sequence routes. All after
rows,consumption,grammar,sources and original ownership are produced. -/
lemma OriginalSequenceMapKeyCompleted.actual_colon_value_frames
    {start rootSlot : SurfPos} {prior events : List Event}
    {before prep middle leafPrep after : ScannerState} {root : Fin before.indents.size} {ch : Char}
    (current : OriginalSequenceMapKeyCompleted start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,':'))) (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ':' = .ok (some middle))
    (colonStep : scanNextToken before = .ok (some middle))
    (next : NextIsSep before) (nic : before.needIndentCheck = false) (real : LastTokenReal before.tokens)
    (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (marked : prep.col ∈ L4YAML.Proofs.RegisterWitness.markedCols prep)
    (own : before.currentIndent = (prep.col:Int))
    (leafWalk : scanNextToken_preprocess middle = .ok (some (leafPrep,ch))) (leafBlock : leafPrep.inFlow = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (content : scanNextToken_dispatchContent
      (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep) ch = .ok after)
    (right : middle.col ≤ leafPrep.col) :
    ∃ returned : Fin after.indents.size, returned.val = root.val ∧
      OriginalSequenceMapCompleted start prior events after returned rootSlot := by
  obtain ⟨first,keySlot,child,keyGram,keyScan,below,key,marks,outer,routeS,routeT⟩ := current.focus
  obtain ⟨line,colon,comments,indent,prepared,saved,fresh⟩ :=
    actual_landed_colon_layout key.corr key.whites next nic real later nonzero walk block dispatch
  have prepRows := preprocess_indents_at_or_right walk (Int.le_of_eq own)
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have activeBlock : active.inFlow = false := by dsimp [active]; split <;> exact block
  have activeFresh : active.simpleKey.possible = true → active.simpleKey.pos.col = active.col := by
    intro _
    dsimp [active]; split <;> exact fresh
  have activeTop : active.currentIndent = (active.col:Int) := by
    rw [currentIndent_of_indents_eq activeRows,currentIndent_of_indents_eq prepRows,activeCol]
    exact own
  have raw := dispatchBlock_colon_scanValue dispatch
  have middleRows : middle.indents = before.indents :=
    (scanValue_rows_at_current activeBlock activeFresh activeTop raw).trans (activeRows.trans prepRows)
  have activeCorr : ScannerSurfCorr active colon := corr_of_allowDirectives_update prepared
  have peek : active.peek? = some ':' := by
    have observed := preprocess_some_peek walk
    dsimp [active]; split <;> exact observed
  obtain ⟨value,token,atValue⟩ := dispatchBlockValue_full_prod active colon activeCorr peek dispatch
  have currentIndent : before.currentIndent = before.indents[child].column := by
    have last := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
    change before.currentIndent = before.indents[child.val].column
    simpa only [key.top] using last
  have ownWidth : prep.col = width before child := by unfold width; omega
  let midChild : Fin middle.indents.size := ⟨child.val,by rw [middleRows]; exact child.isLt⟩
  have midRow : middle.indents[midChild] = before.indents[child] := by simp only [middleRows]; rfl
  have midWidth : width middle midChild = width before child := by simp only [width,midRow]
  have midTop : midChild.val = middle.indents.size-1 := by change child.val = middle.indents.size-1; simpa only [middleRows] using key.top
  have valueColumn : value.col = width middle midChild+1 := by
    have actual : value.col = colon.col+1 := by cases token; rfl
    rw [prepared.col_eq,ownWidth,← midWidth] at actual
    exact actual
  have physical := actual_marked_colon_physical bundle key.corr key.whites next nic real later nonzero walk block dispatch marked
  have actualColumn := atValue.col_eq
  have positive : 0 < leafPrep.col := by omega
  have notDoc : (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep).col = 0 →
      atDocumentBoundary (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep) = false := by
    intro zero
    have same : (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep).col = leafPrep.col := by split <;> rfl
    rw [same] at zero
    omega
  have floor : IndentFloor middle (prep.col+1) :=
    indicator_floor_colon_at_col_of_save prepared.col_eq prepared activeBlock fresh walk dispatch
  obtain ⟨gram,scan,atScan,whites,leafRows,leafCover,_,_,valueT,valueS⟩ :=
    actual_proper_block_leaf .blockOut (bundle.step colonStep) atValue midTop valueColumn
      (by rw [midRow]; exact key.source.surface.nonnegative)
      (dispatchBlock_colon_next activeBlock peek dispatch) floor.1 (dispatchBlock_colon_offerPred dispatch)
      leafWalk leafBlock notDoc amp alias tag literal folded content (by omega)
  have rows : after.indents = before.indents := leafRows.trans middleRows
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by dsimp [active]; split <;> exact sound.slots
  have middleCover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols middle, c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have actual := (L4YAML.Proofs.RegisterWitness.scanValue_markedCols raw
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active) activeSlots).mem member
    have atPrep : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using actual
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem atPrep
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c ∈ L4YAML.Proofs.RegisterWitness.markedCols before :=
    fun c member => middleCover c (leafCover c member)
  have consumed : width before child ∉ L4YAML.Proofs.RegisterWitness.markedCols middle := by
    have cols : middle.col = prep.col+1 := by
      have lit : value.col = colon.col+1 := by cases token; rfl
      have a := atValue.col_eq
      have b := prepared.col_eq
      omega
    simpa only [cols,Nat.add_sub_cancel,ownWidth] using physical.2
  let returned : Fin after.indents.size := ⟨root.val,by rw [rows]; exact root.isLt⟩
  let actual : Fin after.indents.size := ⟨child.val,by rw [rows]; exact child.isLt⟩
  have rootRow : after.indents[returned] = before.indents[root] := by simp only [rows]; rfl
  have childRow : after.indents[actual] = before.indents[child] := by simp only [rows]; rfl
  have rootWidths : width after returned = width before root := by simp only [width,rootRow]
  have childWidths : width after actual = width before child := by simp only [width,childRow]
  have path := sequenceFramePath_reindex rows (show returned.val = root.val from rfl) rootRow
  have mapHead := sequenceFramePath_map_head below key.top key.mapping
  have surfaceTarget : SeqFill after returned rootSlot = SeqFill before root rootSlot := by funext ending; simp only [SeqFill,rootWidths]
  have traceTarget : TraceSeqFill after returned rootSlot = TraceSeqFill before root rootSlot := by funext ending actual; simp only [TraceSeqFill,rootWidths]
  have completed := (key.owner_family bundle).actual_colon_value bundle walk block dispatch colonStep next nic real later nonzero marked
    leafWalk leafBlock notDoc amp alias tag literal folded content right
  obtain ⟨blockPos,liveScan,closed,opened,state,pending,liveCorr,coupled⟩ := completed.live
  have sameScan : liveScan = scan := ScannerSurfCorr_unique liveCorr atScan
  subst liveScan
  refine ⟨returned,rfl,current.original.reindex rootRow (fun c member _ => cover c member),
    current.retained.reindex rootRow (fun c member _ => cover c member),?_,?_,
    key.sources.restrict (RowsFrom.of_eq rows) cover,gram,scan,blockPos,closed,opened,atScan,whites,state,pending,coupled,?_,?_⟩
  · intro c member
    rcases marks c (cover c member) with older | ownMark
    · simpa only [rootWidths] using older
    · exact False.elim (consumed (ownMark ▸ leafCover c member))
  · intro level above belowTop
    let former : Fin before.indents.size := ⟨level.val,by have := level.isLt; simpa only [rows] using this⟩
    have sameRow : after.indents[level] = before.indents[former] := by simp only [rows]; rfl
    rw [sameRow]
    have belowChild : former.val < child.val := by simpa only [rows,← key.top] using belowTop
    exact outer former above belowChild
  · intro mid trailing
    rw [surfaceTarget,path,mapHead]
    refine KeyFrames.mapLevel (width before child) _ mid ?_ ?_
    · intro frame member
      have bound := sequenceFramePath_width bundle.mono frame (List.mem_of_mem_tail member)
      unfold width
      rw [currentIndent] at bound
      exact bound
    · intro ending tail
      exact routeS ending (.mk _ _ _ _ (.explicit _ _ _ _ _ _ _ key.token (key.keyS line comments)
        (ownWidth ▸ indent) token (midWidth ▸ valueS mid trailing)) tail)
  · intro mid trailing
    rw [traceTarget,path,mapHead]
    refine .level _ _ mid events ?_
    intro ending future tail
    have mapTail : TCompactMapTail (width before child) mid ending future := by simpa only [frameTail,FrameLevel.map,Bool.false_eq_true,ite_false] using tail
    have body : TCompactMap (width before child) first ending future := by
      simpa only [List.nil_append] using TCompactMap.mk _ _ _ _ [] future
        (.explicit _ _ _ _ _ _ _ [] [] key.token (key.keyT line comments) (ownWidth ▸ indent) token (midWidth ▸ valueT mid trailing)) mapTail
    exact routeT ending future body

/-- All surviving owners come from the SAME original root and the actual
mixed-frame return,with no independent after-owner certificate. -/
lemma OriginalSequenceMapCompleted.owner_family {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceMapCompleted start prior events sc root rootSlot) :
    CompletedOwnerFamily start (prior++events) sc := by
  obtain ⟨gram,scan,block,closed,opened,corr,whites,state,_,coupled,surface,trace⟩ := current.route
  have owners := current.retained gram sc events (fun _ member _ => member)
    (fun mid comments => ⟨(surface mid comments).close,(trace mid comments).close⟩)
  exact ⟨⟨gram,scan,corr,whites,fun column member => owners column member (current.marks column member)⟩,
    block,closed,opened,state,coupled⟩

/-- The completed mixed item owes the original outer sequence's arbitrary
future tail. Removing its inner frames pays that exact surface R2 packet;
the outer tail is supplied by the consumer,not silently closed here. -/
lemma OriginalSequenceMapCompleted.pending_content_pack_root {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceMapCompleted start prior events sc root rootSlot) :
    ∃ (gram scan : SurfPos) (level : Fin sc.indents.size),
      ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
      ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
        ∀ mid, SSLComments gram mid →
          ∀ ending, SCompactSeqTail (width sc level) mid ending → ExplValueLine start column ending := by
  obtain ⟨gram,scan,_,_,_,corr,whites,_,_,_,surface,_⟩ := current.route
  refine ⟨gram,scan,root,corr,whites,?_⟩
  intro column member mid comments ending tail
  have frames := surface mid comments
  change KeyFrames (SeqFill sc root rootSlot)
    (((sc.indents.toList.drop (root.val+1)).map rowFrame).reverse ++ [FrameLevel.seq (width sc root)]) mid at frames
  have rootFrames := KeyFrames.pop (((sc.indents.toList.drop (root.val+1)).map rowFrame).reverse) frames
  cases rootFrames with
  | level _ _ _ _ continuation =>
    have actualTail : (FrameLevel.seq (width sc root)).tail mid ending := by
      simpa only [FrameLevel.tail,FrameLevel.seq,ite_true] using tail
    exact current.original.surface.resume ending (continuation ending actualTail).close
      column member (current.marks column member)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
