import OriginalImplicitColon
import ActualFlowKeyMetadata
import FrozenOriginalSequence
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.TabIndentBridge
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.CursorSpan
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
abbrev FlowKeyActive (s : ScannerState) :=
  if s.allowDirectives then {s with allowDirectives:=false,documentEverStarted:=true} else s
/-- Actual flow opening, arbitrary first-close path and successful implicit
colon produce the LIVE eventful value phase from the SAME original pending
sequence. The before-key source and exact new key-event delta stay distinct.
No caller after key,opening,row,source,owner,route or value-park premise. -/
lemma OriginalSequencePending.actual_flow_value_park {start rootSlot : SurfPos} {prior events : List Event}
    {before openPrep opened read prep after : ScannerState} {root : Fin before.indents.size} {ch : Char}
    (current : OriginalSequencePending start prior events before root rootSlot)
    (surface : SDepth0 start before) (bundle : ScanBundle before) (zero : before.flowLevel=0)
    (openingWalk : scanNextToken_preprocess before=.ok (some (openPrep,ch)))
    (openingDispatch : scanNextToken_dispatchFlowIndicators (FlowKeyActive openPrep) ch=.ok (some opened))
    (openingStep : scanNextToken before=.ok (some opened)) (positive : 1≤opened.flowLevel)
    (proper : before.currentIndent<(openPrep.col:Int))
    (fresh : openPrep.simpleKey.pos=openPrep.currentPos)
    (sync : L4YAML.Proofs.FlowSync.FlowSync (FlowKeyActive openPrep))
    (openedSync : L4YAML.Proofs.FlowSync.FlowSync opened)
    (flowPath : FlowClosePath opened read) (back : read.peekBack?=some ']' ∨ read.peekBack?=some '}')
    (walk : scanNextToken_preprocess read=.ok (some (prep,':'))) (block : prep.inFlow=false)
    (dispatch : scanNextToken_dispatchBlockIndicators prep ':'=.ok (some after))
    (actual : scanNextToken read=.ok (some after))
    (live : (scanValueClearKey prep).simpleKey.possible=true)
    (nonempty : prep.simpleKey.pos.offset<prep.offset) :
    ∃ (keyEvents : List Event) (returned : Fin after.indents.size),returned.val=root.val ∧
      goOut read.tokens.toList []=((prior++events)++keyEvents,[]) ∧
      OriginalSequenceImplicitValue start prior events after returned rootSlot keyEvents := by
  obtain ⟨slot,parent,top,slotColumn,corr,parentSource,parentRetained⟩ := current.original_source bundle
  obtain ⟨routeSlot,routeParent,blockPos,closed,openedEvents,routeTop,_,routeCorr,state,_,coupled,holeS,holeT⟩ := current.route
  have sameSlot : routeSlot=slot := ScannerSurfCorr_unique routeCorr corr
  have sameParent : routeParent=parent := Fin.ext (routeTop.trans top.symm)
  subst routeSlot
  subst routeParent
  obtain ⟨first,preparedFirst⟩ := scanNextToken_preprocess_corr before slot corr openPrep ch openingWalk
  let atOpen:=FlowKeyActive openPrep
  have atFirst : ScannerSurfCorr atOpen first := corr_of_allowDirectives_update preparedFirst
  have openFresh : atOpen.simpleKey.pos=atOpen.currentPos := by dsimp [atOpen,FlowKeyActive]; split <;> exact fresh
  have openZero : atOpen.flowLevel=0 := by
    have level:=preprocess_preserves_flowLevel before openPrep ch openingWalk
    dsimp [atOpen,FlowKeyActive]; split <;> change openPrep.flowLevel=0 <;> omega
  have openEvents : goOut openPrep.tokens.toList []=(prior++events,[]) := by
    simpa only [coupled] using (preprocess_goOut openingWalk).trans state.events
  have motion : FlowMotion start first (prior++events) opened :=
    FlowMotion.open openingStep zero positive openingWalk preparedFirst openEvents surface
      (open_step_bracket openingStep zero positive).1 bundle
  obtain ⟨colon,value,keyEvents,prepared,token,atValue,key,keyCoupled⟩ :=
    motion.actual_implicit_key openingDispatch atFirst openZero sync openedSync positive openFresh
      flowPath back walk dispatch block live nonempty
  have noTabsOpen:=motion.original_key_spaces openingDispatch atFirst openZero sync openedSync positive openFresh
    flowPath walk prepared dispatch block live nonempty
  have openInput : atOpen.input=before.input := by
    have input:=preprocess_input openingWalk
    dsimp [atOpen,FlowKeyActive]; split <;> exact input
  have noTabs : ∀ leading,leading.chars <:+ before.input.toList →
      ¬ (∃ a b,GStar SSWhite leading a ∧ SSWhite a b ∧ a.chars.head?=some '\t' ∧ GStar SSWhite b first) := by
    intro leading located
    apply noTabsOpen leading
    rw [openInput]
    exact located
  have layout:=actual_scalar_key_layout corr current.next openingWalk preparedFirst
  have located:=corr_chars_suffix corr
  have initialColumn : before.currentIndent=before.indents[parent].column := by
    change before.currentIndent=before.indents[parent.val].column
    simpa only [top] using L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
  have properKey : width before parent<first.col := by
    have actualCol:=preparedFirst.col_eq
    have nonnegative:=parentSource.surface.nonnegative
    unfold width
    omega
  have openPrepRows:=preprocess_indents_at_or_right openingWalk (Int.le_of_lt proper)
  have openActiveRows : atOpen.indents=openPrep.indents := by dsimp [atOpen,FlowKeyActive]; split <;> rfl
  have openActiveMarks : atOpen.pendingKeys=openPrep.pendingKeys := by dsimp [atOpen,FlowKeyActive]; split <;> rfl
  have openedRows : opened.indents=before.indents :=
    (L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents openingDispatch).trans (openActiveRows.trans openPrepRows)
  have openedMarks:=L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys openingDispatch
  change opened.pendingKeys=atOpen.pendingKeys at openedMarks
  have openCover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols opened,c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have prepMember : c ∈ L4YAML.Proofs.RegisterWitness.markedCols openPrep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,openedRows,openedMarks,openActiveMarks,openPrepRows] using member
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols openingWalk (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem prepMember
  obtain ⟨flowRows,flowMarks⟩ := flow_close_original_rows positive flowPath
  have readRows : read.indents=before.indents := flowRows.trans openedRows
  have readCover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols read,c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    apply openCover c
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,flowRows,flowMarks] using member
  have openedInput : opened.input=before.input := (dispatchFlow_motion openingDispatch).1.symm.trans openInput
  have frozen:=current.freeze bundle
  obtain ⟨openedRoot,openedSame,openedFrozen⟩ := frozen.restrict openedRows openCover openedInput
  obtain ⟨readRoot,readSame,readFrozen⟩ := openedFrozen.flow_path positive motion.noDirectives flowPath
  have readRootSame : readRoot.val=root.val := readSame.trans openedSame
  have readRootRow : read.indents[readRoot]=before.indents[root] := by
    have found : read.indents[readRoot.val]?=some before.indents[root] := by
      rw [readRootSame,readRows]
      exact Array.getElem?_eq_getElem root.isLt
    rw [Array.getElem?_eq_getElem readRoot.isLt] at found
    exact Option.some.inj found
  have readBundle:=flowPath.scan_bundle (bundle.step openingStep)
  let active:=prep
  have activeRows : active.indents=prep.indents := rfl
  have activeMarks : active.pendingKeys=prep.pendingKeys := rfl
  have activeKey : active.simpleKey=prep.simpleKey := rfl
  have activeLine : active.line=prep.line := rfl
  have activeTokens : active.tokens=prep.tokens := rfl
  have activeBlock : active.inFlow=false := block
  have raw:=dispatchBlock_colon_scanValue dispatch
  have identity : prep.simpleKey=atOpen.simpleKey :=
    L4YAML.Proofs.SavedFramePath.original_key_after_path openZero sync openingDispatch openedSync positive
      motion.noDirectives flowPath walk nonempty
  have cleared := L4YAML.Proofs.KeySnapshot.surviving_clear_identity active live
  have activePossible : active.simpleKey.possible=true := by rw [← cleared]; exact live
  have prepPossible : prep.simpleKey.possible=true := by rw [← activeKey]; exact activePossible
  have clearFields := L4YAML.Proofs.ColFloor.scanValueClearKey_fields active
  have line := L4YAML.Proofs.ColFloor.scanValueValidate_key_line (scanValue_validation_of_success raw)
    (clearFields.2.2.2.2.1.trans activeBlock) live
  rw [cleared,activeKey,clearFields.1,activeLine] at line
  have floorPrep := L4YAML.Proofs.ColFloor.preprocess_colfloor walk readBundle.cf readBundle.base
  have behind := floorPrep.key prepPossible
  have keyColumnLe : prep.simpleKey.pos.col≤prep.col := by
    unfold L4YAML.Proofs.ColFloor.Behind at behind
    omega
  have firstColumn : prep.simpleKey.pos.col=first.col := by rw [identity,openFresh]; exact atFirst.col_eq.symm
  have currentIndent : before.currentIndent=before.indents[parent].column := by
    have last := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
    change before.currentIndent=before.indents[parent.val].column
    simpa only [top] using last
  have nonnegative := parentSource.surface.nonnegative
  have beforeProper : before.currentIndent<(first.col:Int) := by
    unfold width at properKey
    omega
  have readIndent : read.currentIndent=before.currentIndent := currentIndent_of_indents_eq readRows
  have prepRowsRead := preprocess_indents_at_or_right walk (by rw [readIndent]; omega : read.currentIndent≤(prep.col:Int))
  have prepRows := prepRowsRead.trans readRows
  have activeProper : active.currentIndent<(active.simpleKey.pos.col:Int) := by
    rw [currentIndent_of_indents_eq activeRows,currentIndent_of_indents_eq prepRows,activeKey,firstColumn]
    exact beforeProper
  let newRow : IndentEntry := {column:=(first.col:Int),isSequence:=false}
  have pushed : after.indents=before.indents.push newRow := by
    rw [scanValue_implicit_rows activeBlock live activeProper raw]
    simp only [activeRows,prepRows,activeKey,firstColumn,newRow]
  have size : after.indents.size=before.indents.size+1 := by rw [pushed]; simp
  let returned : Fin after.indents.size := ⟨root.val,by omega⟩
  let keptParent : Fin after.indents.size := ⟨parent.val,by omega⟩
  let child : Fin after.indents.size := ⟨before.indents.size,by omega⟩
  have rootRow : after.indents[returned]=before.indents[root] := by
    have found : after.indents[returned.val]?=some before.indents[root] :=
      (congrArg (fun rows : Array IndentEntry => rows[root.val]?) pushed).trans (Array.getElem?_push_lt root.isLt)
    rw [Array.getElem?_eq_getElem returned.isLt] at found
    exact Option.some.inj found
  have parentRow : after.indents[keptParent]=before.indents[parent] := by
    have found : after.indents[keptParent.val]?=some before.indents[parent] :=
      (congrArg (fun rows : Array IndentEntry => rows[parent.val]?) pushed).trans (Array.getElem?_push_lt parent.isLt)
    rw [Array.getElem?_eq_getElem keptParent.isLt] at found
    exact Option.some.inj found
  have childRow : after.indents[child]=newRow := by
    have found : after.indents[child.val]?=some newRow := by change after.indents[before.indents.size]?=_; rw [pushed]; simp
    rw [Array.getElem?_eq_getElem child.isLt] at found
    exact Option.some.inj found
  have rootWidth : width after returned=width before root := by simp only [width,rootRow]
  have parentWidth : width after keptParent=width before parent := by simp only [width,parentRow]
  have childWidth : width after child=first.col := by simp only [width,childRow,newRow,Int.toNat_natCast]
  have childTop : child.val=after.indents.size-1 := by dsimp [child]; omega
  have adjacent : child.val=keptParent.val+1 := by dsimp [child,keptParent]; omega
  have opening : MapOpening after keptParent child slot first := layout.map_opening located noTabs
    (by rw [parentWidth]; exact slotColumn) childWidth (by rw [parentWidth,childWidth]; exact properKey)
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk readBundle.sound readBundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := sound.slots
  have coverRead : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,c ∈ L4YAML.Proofs.RegisterWitness.markedCols read := by
    intro c member
    have atActive := (L4YAML.Proofs.RegisterWitness.scanValue_markedCols raw
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active) activeSlots).mem member
    have atPrep : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using atActive
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self read)).mem atPrep
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,c ∈ L4YAML.Proofs.RegisterWitness.markedCols before :=
    fun c member => readCover c (coverRead c member)
  have original := readFrozen.original.reindex (rootRow.trans readRootRow.symm) (fun c member _ => coverRead c member)
  have retained := readFrozen.retained.reindex (rootRow.trans readRootRow.symm) (fun c member _ => coverRead c member)
  have parentPair := parentSource.reindex parentRow (fun c member _ => cover c member)
  have parentKeep := parentRetained.reindex parentRow (fun c member _ => cover c member)
  have afterBundle := readBundle.step actual
  have mapPair := parentPair.map_child_source opening afterBundle.mono adjacent
  have mapRetain := parentKeep.map opening afterBundle.mono adjacent
  have allSources : MappingSourcePairs start after := by
    intro level positive mapping
    by_cases old : level.val<before.indents.size
    · let former : Fin before.indents.size := ⟨level.val,old⟩
      have found : after.indents[level.val]?=some before.indents[former] :=
        (congrArg (fun rows : Array IndentEntry => rows[level.val]?) pushed).trans (Array.getElem?_push_lt old)
      rw [Array.getElem?_eq_getElem level.isLt] at found
      have row := Option.some.inj found
      obtain ⟨oldFirst,oldPrior,pair⟩ := current.sources former (row ▸ positive) (row ▸ mapping)
      exact ⟨oldFirst,oldPrior,pair.reindex row (fun c member _ => cover c member)⟩
    · have same : level=child := Fin.ext (by have := level.isLt; dsimp [child]; omega)
      subst level
      exact ⟨first,prior++events,mapPair⟩
  have path := sequenceFramePath_push pushed (show returned.val=root.val from rfl) rootRow
  have newFrame : rowFrame newRow=FrameLevel.map (width after child) := by simp only [rowFrame,newRow,Bool.false_eq_true,ite_false,childWidth,Int.toNat_natCast]
  have surfaceTarget : SeqFill after returned rootSlot=SeqFill before root rootSlot := by funext ending; simp only [SeqFill,rootWidth]
  have traceTarget : TraceSeqFill after returned rootSlot=TraceSeqFill before root rootSlot := by funext ending future; simp only [TraceSeqFill,rootWidth]
  have wholeS : ∀ ending,SCompactMap (width after child) first ending →
      KeyFrames (SeqFill before root rootSlot) (sequenceFramePath before root) ending := by
    intro ending body
    exact opening.sequence_frames (fun ending item => holeS ending (parentWidth ▸ item)) ending body
  have wholeT : ∀ ending future,TCompactMap (width after child) first ending future →
      TResumeFrames (TraceSeqFill before root rootSlot) (sequenceFramePath before root) ending (events++future) := by
    intro ending future body
    exact opening.trace_sequence_frames (fun ending future item => holeT ending future (parentWidth ▸ item)) ending future body
  have routeS : ∀ ending,SBlockNode (width after child+1) .blockOut value ending →
      KeyFrames (SeqFill after returned rootSlot) (sequenceFramePath after returned) ending := by
    intro ending node
    rw [surfaceTarget,path,newFrame]
    refine KeyFrames.mapLevel _ _ ending ?_ ?_
    · intro frame member
      have bound := sequenceFramePath_width bundle.mono frame member
      rw [currentIndent] at bound
      rw [childWidth]
      unfold width at properKey
      omega
    · intro final tail
      exact wholeS final (.mk _ _ _ _ (.implicitKeyNode _ _ _ _ _ key.to_surface token node) tail)
  have routeT : ∀ ending future,TBlockNode (width after child+1) .blockOut value ending future →
      TResumeFrames (TraceSeqFill after returned rootSlot) (sequenceFramePath after returned) ending ((events++keyEvents)++future) := by
    intro ending future node
    rw [traceTarget,path,newFrame]
    refine .level _ _ ending ((events++keyEvents)++future) ?_
    intro final tailEvents tail
    have actualTail : TCompactMapTail (width after child) ending final tailEvents := by simpa only [frameTail,FrameLevel.map,Bool.false_eq_true,ite_false] using tail
    have body : TCompactMap (width after child) first final ((keyEvents++future)++tailEvents) :=
      TCompactMap.mk _ _ _ _ (keyEvents++future) tailEvents
        (.implicitKeyNode _ _ _ _ _ keyEvents future key token node) actualTail
    simpa only [List.append_assoc] using wholeT final ((keyEvents++future)++tailEvents) body
  have totalCoupled : closed++(openedEvents++keyEvents)=(prior++events)++keyEvents := by
    rw [← List.append_assoc,coupled]
  have stateActive : DocBridge.TSLYamlStream start active blockPos closed (openedEvents++keyEvents) [] :=
    ⟨state.stream,by rw [activeTokens,totalCoupled]; exact (preprocess_goOut walk).trans keyCoupled⟩
  have slotsPrep : prep.simpleKey.possible=true → ∀ i t,
      i=prep.simpleKey.tokenIndex ∨ i=prep.simpleKey.tokenIndex+1 →
      prep.tokens.toList[i]?=some t → t.val=.placeholder := by
    intro hp i t hi ht
    obtain ⟨h1,h2,h3,h4⟩ :=
      (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv read prep ':' walk readBundle.akpi).1 hp
    rw [Array.getElem?_toList] at ht
    rcases hi with rfl | rfl
    · rw [Array.getElem?_eq_getElem h1] at ht
      cases ht
      exact h3 h1
    · rw [Array.getElem?_eq_getElem h2] at ht
      cases ht
      exact h4 h2
  have slotsActive : active.simpleKey.possible=true → ∀ i t,
      i=active.simpleKey.tokenIndex ∨ i=active.simpleKey.tokenIndex+1 →
      active.tokens.toList[i]?=some t → t.val=.placeholder := by
    simpa only [activeKey,activeTokens] using slotsPrep
  have activeCorr : ScannerSurfCorr active colon := prepared
  have peek : active.peek?=some ':' := preprocess_some_peek walk
  have activeNic : active.needIndentCheck=false := preprocess_nic_false_of_noflow read prep ':' walk block
  have afterNic : after.needIndentCheck=false :=
    (L4YAML.Proofs.PreprocessIndentStable.scanValue_needIndentCheck raw).trans activeNic
  have afterCurrent : after.currentIndent=after.indents[child].column := by
    have last := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last afterBundle.base.size_pos
    change after.currentIndent=after.indents[child.val].column
    simpa only [childTop] using last
  have floor : IndentFloor after (width after child+1) := by
    refine ⟨afterNic,?_⟩
    unfold minContentIndentOf
    rw [afterCurrent,childRow]
    dsimp [newRow]
    rw [childWidth]
    omega
  have afterNext := dispatchBlock_colon_next activeBlock peek dispatch
  have closing : ∀ actualValue ending future,GLit ':' colon actualValue →
      TBlockNode (width after child+1) .blockOut actualValue ending future →
      TLYamlStream start ending (closed++(openedEvents++keyEvents)++future) := by
    intro actualValue ending future actualToken node
    have same : actualValue=value := by cases actualToken; cases token; rfl
    subst actualValue
    have paid := original.trace ending ((events++keyEvents)++future) (routeT ending future node).close
    simpa only [totalCoupled,List.append_assoc] using paid
  obtain ⟨actualValue,_,actualCorr,afterState,afterPending⟩ :=
    TPendingNode.colon_step stateActive activeCorr peek dispatch slotsActive closing floor afterNext
  have same : actualValue=value := ScannerSurfCorr_unique actualCorr atValue
  subst actualValue
  have valueColumn : width after child+1≤value.col := by
    have lit : value.col=colon.col+1 := by cases token; rfl
    rw [prepared.col_eq] at lit
    rw [childWidth]
    omega
  refine ⟨keyEvents,returned,rfl,?_,original,retained,?_,?_,allSources,afterNext,
    dispatchBlock_colon_offerPred dispatch,afterNic,first,value,child,blockPos,closed,openedEvents++keyEvents,
    childTop,?_,?_,mapPair,mapRetain,atValue,valueColumn,afterState,afterPending,
    totalCoupled,routeS,routeT⟩
  · exact keyCoupled
  · intro c member
    rw [rootWidth]
    exact current.marks c (cover c member)
  · intro level above belowTop
    have old : level.val<before.indents.size := by omega
    let former : Fin before.indents.size := ⟨level.val,old⟩
    have found : after.indents[level.val]?=some before.indents[former] :=
      (congrArg (fun rows : Array IndentEntry => rows[level.val]?) pushed).trans (Array.getElem?_push_lt old)
    rw [Array.getElem?_eq_getElem level.isLt] at found
    have row := Option.some.inj found
    change after.indents[level.val].isSequence=true
    rw [row]
    exact current.higher former above
  · have bound := root.isLt
    dsimp [returned,child]
    omega
  · rw [childRow]

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
