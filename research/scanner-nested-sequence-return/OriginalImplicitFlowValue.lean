import OriginalImplicitColon
import OriginalSequenceMapReturn
import ActualProperBlockLeaf
import OriginalSequenceFlowOpening
import ActualFlowCloseBack
import ActualFlowKeyMetadata
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackCover
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

lemma flow_close_offset_pos {before after : ScannerState} (path : FlowClosePath before after) : 0<after.offset := by
  induction path with
  | close step _ => have progress:=L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress _ _ step;omega
  | step _ _ _ ih => exact ih

lemma proper_value_flow_separation {before prep : ScannerState} {slot opening : SurfPos}
    {parent : Fin before.indents.size} {ch : Char}
    (bundle : ScanBundle before) (corr : ScannerSurfCorr before slot)
    (top : parent.val=before.indents.size-1) (column : width before parent+1≤slot.col)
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

/-- Arbitrary actual flow VALUES preserve the original sequence hole and
append key/value event deltas exactly once. Grammar, event coupling, marks,
rows and the completed original root are PRODUCED from the real opening
and any finite first-close path; no caller after node/source/owner. -/
lemma OriginalSequenceImplicitValue.actual_flow_value {start rootSlot : SurfPos} {prior events keyEvents : List Event}
    {before prep opened after : ScannerState} {root : Fin before.indents.size} {ch : Char}
    (current : OriginalSequenceImplicitValue start prior events before root rootSlot keyEvents)
    (surfaceBefore : SDepth0 start before) (bundle : ScanBundle before) (zero : before.flowLevel=0)
    (walk : scanNextToken_preprocess before=.ok (some (prep,ch)))
    (raw : scanNextToken_dispatchFlowIndicators
      (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep) ch=.ok (some opened))
    (actual : scanNextToken before=.ok (some opened)) (positive : 1≤opened.flowLevel)
    (proper : before.currentIndent<(prep.col:Int)) (path : FlowClosePath opened after) :
    ∃ (valueEvents : List Event) (returned : Fin after.indents.size), returned.val=root.val ∧
      goOut after.tokens.toList []=(((prior++events)++keyEvents)++valueEvents,[]) ∧
      SDepth0 start after ∧
      OriginalSequenceMapCompleted start prior ((events++keyEvents)++valueEvents) after returned rootSlot := by
  obtain ⟨first,value,child,blockPos,closed,openedEvents,top,below,mapping,pair,keep,corr,column,state,_,coupledRaw,routeS,routeT⟩ := current.focus
  obtain ⟨opening,prepared⟩ := scanNextToken_preprocess_corr before value corr prep ch walk
  have currentIndent : before.currentIndent=before.indents[child].column := by
    have last:=L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
    change before.currentIndent=before.indents[child.val].column
    simpa only [top] using last
  have physical:=open_step_bracket actual zero positive
  have bracket:=physical.2 prep ch walk
  have separation := proper_value_flow_separation bundle corr top column pair.surface.nonnegative
    current.next current.nic walk prepared bracket proper
  have prepRows:=preprocess_indents_at_or_right walk (Int.le_of_lt proper)
  let active:=if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep
  change scanNextToken_dispatchFlowIndicators active ch=.ok (some opened) at raw
  have activeRows : active.indents=prep.indents := by dsimp [active];split <;> rfl
  have activeMarks : active.pendingKeys=prep.pendingKeys := by dsimp [active];split <;> rfl
  have openedRows : opened.indents=before.indents :=
    (L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents raw).trans (activeRows.trans prepRows)
  obtain ⟨flowRows,flowMarks⟩ := flow_close_original_rows positive path
  have rows : after.indents=before.indents := flowRows.trans openedRows
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    have openedMember : c ∈ L4YAML.Proofs.RegisterWitness.markedCols opened := by
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,flowRows,flowMarks] using member
    have prepMember : c ∈ L4YAML.Proofs.RegisterWitness.markedCols prep := by
      have rawRows:=L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents raw
      have rawMarks:=L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys raw
      simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,rawRows,rawMarks,activeRows,activeMarks] using openedMember
    exact (L4YAML.Proofs.RegisterWitness.preprocess_markedCols walk (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem prepMember
  have beforeEvents : goOut prep.tokens.toList []=(((prior++events)++keyEvents),[]) := by
    simpa only [coupledRaw] using (preprocess_goOut walk).trans state.events
  have motion:=FlowMotion.open actual zero positive walk prepared beforeEvents surfaceBefore physical.1 bundle
  obtain ⟨surfaceAfter,closedFlow⟩ := motion.close_path positive path
  obtain ⟨gram,valueEvents,atScan,contentAt,eventCoupled⟩ := closedFlow
  have floor : width before child+1≤minContentIndentOf after := by
    unfold minContentIndentOf
    rw [currentIndent_of_indents_eq rows,currentIndent]
    have nonnegative:=pair.surface.nonnegative
    unfold width
    omega
  have content:=contentAt (width before child+1) floor
  have whites : GStar SSWhite gram gram := .nil _
  have nodeT : ∀ mid,SSLComments gram mid → TBlockNode (width before child+1) .blockOut value mid valueEvents := by
    intro mid comments
    exact .flowInBlock _ _ _ _ _ _ _ separation (.content _ _ _ _ _ content) comments
  have nodeS : ∀ mid,SSLComments gram mid → SBlockNode (width before child+1) .blockOut value mid := by
    intro mid comments
    exact .flowInBlock _ _ _ _ _ _ separation (.content _ _ _ _ content.to_surface) comments
  have offset:=flow_close_offset_pos path
  let scan:=gram
  have coupled : closed++openedEvents=prior++(events++keyEvents) := by simpa only [List.append_assoc] using coupledRaw
  let returned : Fin after.indents.size := ⟨root.val,by rw [rows]; exact root.isLt⟩
  let childAfter : Fin after.indents.size := ⟨child.val,by rw [rows]; exact child.isLt⟩
  have rootRow : after.indents[returned]=before.indents[root] := by simp only [rows]; rfl
  have childRow : after.indents[childAfter]=before.indents[child] := by simp only [rows]; rfl
  have rootWidth : width after returned=width before root := by simp only [width,rootRow]
  have path := sequenceFramePath_reindex rows (show returned.val=root.val from rfl) rootRow
  have targetS : SeqFill after returned rootSlot=SeqFill before root rootSlot := by funext ending; simp only [SeqFill,rootWidth]
  have targetT : TraceSeqFill after returned rootSlot=TraceSeqFill before root rootSlot := by funext ending actual; simp only [TraceSeqFill,rootWidth]
  have surface : ∀ mid,SSLComments gram mid →
      KeyFrames (SeqFill after returned rootSlot) (sequenceFramePath after returned) mid := by
    intro mid comments
    rw [targetS,path]
    exact routeS mid (nodeS mid comments)
  have trace : ∀ mid,SSLComments gram mid →
      TResumeFrames (TraceSeqFill after returned rootSlot) (sequenceFramePath after returned) mid ((events++keyEvents)++valueEvents) := by
    intro mid comments
    rw [targetT,path]
    simpa only [List.append_nil] using routeT mid valueEvents (nodeT mid comments)
  have afterState : DocBridge.TSLYamlStream start after blockPos closed (openedEvents++valueEvents) [] :=
    ⟨state.stream,by rw [← List.append_assoc,coupledRaw];exact eventCoupled⟩
  have afterPending : TPendingNode start after false blockPos scan closed (openedEvents++valueEvents) [] :=
    .pendingContent blockPos scan gram closed (openedEvents++valueEvents) (by
      intro mid comments
      have paid := current.original.trace mid ((events++keyEvents)++valueEvents) (routeT mid valueEvents (nodeT mid comments)).close
      rw [← List.append_assoc,coupledRaw]
      simpa only [List.append_assoc] using paid) whites offset
  refine ⟨valueEvents,returned,rfl,eventCoupled,surfaceAfter,current.original.reindex rootRow (fun c member _ => cover c member),
    current.retained.reindex rootRow (fun c member _ => cover c member),?_,?_,
    current.sources.restrict (RowsFrom.of_eq rows) cover,gram,scan,blockPos,closed,(openedEvents++valueEvents),
    atScan,whites,afterState,afterPending,(by rw [← List.append_assoc,coupledRaw];simp only [List.append_assoc]),surface,trace⟩
  · intro c member
    rw [rootWidth]
    exact current.marks c (cover c member)
  · intro level above belowTop
    let former : Fin before.indents.size := ⟨level.val,by have := level.isLt; simpa only [rows] using this⟩
    have row : after.indents[level]=before.indents[former] := by simp only [rows]; rfl
    rw [row]
    exact current.outer former above (by simpa only [rows] using belowTop)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
