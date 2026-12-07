import ImplicitSavedKeyOpening
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.TabIndentBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.IndentStackCover
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Actual implicit value park over the SAME original sequence root. The
map's first key/source/retention and actual row are linked;both value-node
routes retain the original OPEN outer sequence tails. The map source is
before the key; keyEvents indexes the consumed key delta in the live
scanner/trace continuation. Its default[] preserves the scalar API. -/
structure OriginalSequenceImplicitValue (start : SurfPos) (prior events : List Event)
    (sc : ScannerState) (root : Fin sc.indents.size) (rootSlot : SurfPos)
    (keyEvents : List Event := []) : Prop where
  original : SeqSlotPair start rootSlot prior sc root
  retained : SeqTraceRetain start rootSlot prior sc root
  marks : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,column≤width sc root
  outer : ∀ level : Fin sc.indents.size,root.val<level.val → level.val<sc.indents.size-1 → sc.indents[level].isSequence=true
  sources : MappingSourcePairs start sc
  next : NextIsSep sc
  offer : OfferPred sc.tokens
  nic : sc.needIndentCheck=false
  focus : ∃ (first value : SurfPos) (child : Fin sc.indents.size) (block : SurfPos) (closed opened : List Event),
    child.val=sc.indents.size-1 ∧ root.val<child.val ∧ sc.indents[child].isSequence=false ∧
    MapSourcePair start first (prior++events) sc child ∧ MapTraceRetain start first (prior++events) sc child ∧
    ScannerSurfCorr sc value ∧ width sc child+1≤value.col ∧
    DocBridge.TSLYamlStream start sc block closed opened [] ∧
    TPendingNode start sc false block value closed opened [] ∧ closed++opened=(prior++events)++keyEvents ∧
    (∀ ending,SBlockNode (width sc child+1) .blockOut value ending →
      KeyFrames (SeqFill sc root rootSlot) (sequenceFramePath sc root) ending) ∧
    (∀ ending actual,TBlockNode (width sc child+1) .blockOut value ending actual →
      TResumeFrames (TraceSeqFill sc root rootSlot) (sequenceFramePath sc root) ending ((events++keyEvents)++actual))

/-- The real nonempty saved-key ':' commits the mapping alternative. All
new rows/sources/ownership/space geometry and BOTH value/outer routes are
PRODUCED. No caller after row,opening,key,no-break or owner premise. -/
lemma OriginalSequenceImplicitRead.actual_colon {start rootSlot : SurfPos} {prior events : List Event}
    {before prep after : ScannerState} {root : Fin before.indents.size}
    (current : OriginalSequenceImplicitRead start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before=.ok (some (prep,':'))) (block : prep.inFlow=false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep) ':'=.ok (some after))
    (actual : scanNextToken before=.ok (some after))
    (live : (scanValueClearKey (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep)).simpleKey.possible=true)
    (nonempty : prep.simpleKey.pos.offset<prep.offset) :
    ∃ returned : Fin after.indents.size,returned.val=root.val ∧
      OriginalSequenceImplicitValue start prior events after returned rootSlot := by
  obtain ⟨slot,first,parent,top,slotColumn,properKey,reading,parentSource,parentRetained,layout,located,holeS,holeT⟩ := current.focus
  obtain ⟨colon,value,prepared,token,atValue,key⟩ := reading.actual_colon_key walk block dispatch live nonempty
  have noTabs := reading.actual_colon_key_spaces walk block dispatch live nonempty
  let active := if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep
  have activeRows : active.indents=prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys=prep.pendingKeys := by dsimp [active]; split <;> rfl
  have activeKey : active.simpleKey=prep.simpleKey := by dsimp [active]; split <;> rfl
  have activeLine : active.line=prep.line := by dsimp [active]; split <;> rfl
  have activeTokens : active.tokens=prep.tokens := by dsimp [active]; split <;> rfl
  have activeBlock : active.inFlow=false := by dsimp [active]; split <;> exact block
  have raw := dispatchBlock_colon_scanValue dispatch
  have identity : prep.simpleKey=before.simpleKey :=
    L4YAML.Proofs.SavedFramePath.post_close_nonempty_identity rfl walk nonempty
  have cleared := L4YAML.Proofs.KeySnapshot.surviving_clear_identity active live
  have activePossible : active.simpleKey.possible=true := by rw [← cleared]; exact live
  have prepPossible : prep.simpleKey.possible=true := by rw [← activeKey]; exact activePossible
  have clearFields := L4YAML.Proofs.ColFloor.scanValueClearKey_fields active
  have line := L4YAML.Proofs.ColFloor.scanValueValidate_key_line (scanValue_validation_of_success raw)
    (clearFields.2.2.2.2.1.trans activeBlock) live
  rw [cleared,activeKey,clearFields.1,activeLine] at line
  have floorPrep := L4YAML.Proofs.ColFloor.preprocess_colfloor walk bundle.cf bundle.base
  have behind := floorPrep.key prepPossible
  have keyColumnLe : prep.simpleKey.pos.col≤prep.col := by
    unfold L4YAML.Proofs.ColFloor.Behind at behind
    omega
  have firstColumn : prep.simpleKey.pos.col=first.col := by rw [identity]; exact reading.column.symm
  have currentIndent : before.currentIndent=before.indents[parent].column := by
    have last := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
    change before.currentIndent=before.indents[parent.val].column
    simpa only [top] using last
  have nonnegative := parentSource.surface.nonnegative
  have beforeProper : before.currentIndent<(first.col:Int) := by
    unfold width at properKey
    omega
  have prepRows := preprocess_indents_at_or_right walk (by omega : before.currentIndent≤(prep.col:Int))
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
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound walk bundle.sound bundle.mono
  have activeSlots : L4YAML.Proofs.PendingKeySound.SlotsOk active := by dsimp [active]; split <;> exact sound.slots
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have atActive := (L4YAML.Proofs.RegisterWitness.scanValue_markedCols raw
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self active) activeSlots).mem member
    have atPrep : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using atActive
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem atPrep
  have original := current.completed.original.reindex rootRow (fun c member _ => cover c member)
  have retained := current.completed.retained.reindex rootRow (fun c member _ => cover c member)
  have parentPair := parentSource.reindex parentRow (fun c member _ => cover c member)
  have parentKeep := parentRetained.reindex parentRow (fun c member _ => cover c member)
  have afterBundle := bundle.step actual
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
      obtain ⟨oldFirst,oldPrior,pair⟩ := current.completed.sources former (row ▸ positive) (row ▸ mapping)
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
      TResumeFrames (TraceSeqFill after returned rootSlot) (sequenceFramePath after returned) ending (events++future) := by
    intro ending future node
    rw [traceTarget,path,newFrame]
    refine .level _ _ ending (events++future) ?_
    intro final tailEvents tail
    have actualTail : TCompactMapTail (width after child) ending final tailEvents := by simpa only [frameTail,FrameLevel.map,Bool.false_eq_true,ite_false] using tail
    have body : TCompactMap (width after child) first final (future++tailEvents) := by
      simpa only [List.nil_append] using TCompactMap.mk _ _ _ _ future tailEvents
        (.implicitKeyNode _ _ _ _ _ [] future key token node) actualTail
    simpa only [List.append_assoc] using wholeT final (future++tailEvents) body
  obtain ⟨_,_,blockPos,closed,opened,_,_,state,_,coupled,_,_⟩ := current.completed.route
  have stateActive : DocBridge.TSLYamlStream start active blockPos closed opened [] :=
    ⟨state.stream,by rw [activeTokens]; exact (preprocess_goOut walk).trans state.events⟩
  have slotsPrep : prep.simpleKey.possible=true → ∀ i t,
      i=prep.simpleKey.tokenIndex ∨ i=prep.simpleKey.tokenIndex+1 →
      prep.tokens.toList[i]?=some t → t.val=.placeholder := by
    intro hp i t hi ht
    obtain ⟨h1,h2,h3,h4⟩ :=
      (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_preserves_AllKeysPlaceholderInv before prep ':' walk bundle.akpi).1 hp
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
  have activeCorr : ScannerSurfCorr active colon := corr_of_allowDirectives_update prepared
  have peek : active.peek?=some ':' := by
    have observed := preprocess_some_peek walk
    dsimp [active]; split <;> exact observed
  have activeNic : active.needIndentCheck=false := by
    have observed := preprocess_nic_false_of_noflow before prep ':' walk block
    dsimp [active]; split <;> exact observed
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
      TLYamlStream start ending (closed++opened++future) := by
    intro actualValue ending future actualToken node
    have same : actualValue=value := by cases actualToken; cases token; rfl
    subst actualValue
    have paid := original.trace ending (events++future) (routeT ending future node).close
    simpa only [coupled,List.append_assoc] using paid
  obtain ⟨actualValue,_,actualCorr,afterState,afterPending⟩ :=
    TPendingNode.colon_step stateActive activeCorr peek dispatch slotsActive closing floor afterNext
  have same : actualValue=value := ScannerSurfCorr_unique actualCorr atValue
  subst actualValue
  have valueColumn : width after child+1≤value.col := by
    have lit : value.col=colon.col+1 := by cases token; rfl
    rw [prepared.col_eq] at lit
    rw [childWidth]
    omega
  refine ⟨returned,rfl,original,retained,?_,?_,allSources,afterNext,
    dispatchBlock_colon_offerPred dispatch,afterNic,first,value,child,blockPos,closed,opened,
    childTop,?_,?_,mapPair,mapRetain,atValue,valueColumn,afterState,afterPending,
    (by simpa only [List.append_nil] using coupled),routeS,(by simpa only [List.append_nil] using routeT)⟩
  · intro c member
    rw [rootWidth]
    exact current.completed.marks c (cover c member)
  · intro level above belowTop
    have old : level.val<before.indents.size := by omega
    let former : Fin before.indents.size := ⟨level.val,old⟩
    have found : after.indents[level.val]?=some before.indents[former] :=
      (congrArg (fun rows : Array IndentEntry => rows[level.val]?) pushed).trans (Array.getElem?_push_lt old)
    rw [Array.getElem?_eq_getElem level.isLt] at found
    have row := Option.some.inj found
    change after.indents[level.val].isSequence=true
    rw [row]
    exact current.completed.higher former above
  · have bound := root.isLt
    dsimp [returned,child]
    omega
  · rw [childRow]

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
