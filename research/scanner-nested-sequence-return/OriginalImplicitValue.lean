import OriginalImplicitColon
import OriginalSequenceMapReturn
import ActualProperBlockLeaf
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.IndentStackCover
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Actual implicit value reading completes the entry while preserving
its mapping tail and BOTH outer routes to the SAME original root. The
value may begin to the right of the saved-key row's ordinary floor. -/
lemma OriginalSequenceImplicitValue.actual_leaf_with_key_events {start rootSlot : SurfPos} {prior events keyEvents : List Event}
    {before prep after : ScannerState} {root : Fin before.indents.size} {ch : Char}
    (current : OriginalSequenceImplicitValue start prior events before root rootSlot keyEvents) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before=.ok (some (prep,ch))) (block : prep.inFlow=false)
    (amp : ch≠'&') (alias : ch≠'*') (tag : ch≠'!') (literal : ch≠'|') (folded : ch≠'>')
    (raw : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep) ch=.ok after)
    (proper : before.currentIndent<(prep.col:Int)) :
    ∃ returned : Fin after.indents.size,returned.val=root.val ∧
      OriginalSequenceMapCompleted start prior (events++keyEvents) after returned rootSlot := by
  obtain ⟨first,value,child,blockPos,closed,opened,top,below,mapping,pair,keep,corr,column,state,_,coupledRaw,routeS,routeT⟩ := current.focus
  have coupled : closed++opened=prior++(events++keyEvents) := by
    simpa only [List.append_assoc] using coupledRaw
  have currentIndent : before.currentIndent=before.indents[child].column := by
    have last := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last bundle.base.size_pos
    change before.currentIndent=before.indents[child.val].column
    simpa only [top] using last
  have nonnegative := pair.surface.nonnegative
  have positive : 0<prep.col := by rw [currentIndent] at proper; omega
  have notDoc : (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep).col=0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep)=false := by
    intro zero
    split at zero <;> change prep.col=0 at zero <;> omega
  obtain ⟨gram,scan,atScan,whites,rows,cover,silent,offset,nodeT,nodeS⟩ :=
    actual_proper_block_node_at_or_right .blockOut bundle corr top column nonnegative current.next current.nic current.offer
      walk block notDoc amp alias tag literal folded raw proper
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
      TResumeFrames (TraceSeqFill after returned rootSlot) (sequenceFramePath after returned) mid (events++keyEvents) := by
    intro mid comments
    rw [targetT,path]
    simpa only [List.append_nil] using routeT mid [] (nodeT mid comments)
  have afterState : DocBridge.TSLYamlStream start after blockPos closed opened [] :=
    ⟨state.stream,silent.trans state.events⟩
  have afterPending : TPendingNode start after false blockPos scan closed opened [] :=
    .pendingContent blockPos scan gram closed opened (by
      intro mid comments
      have paid := current.original.trace mid ((events++keyEvents)++[]) (routeT mid [] (nodeT mid comments)).close
      simpa only [List.append_nil,coupled] using paid) whites offset
  refine ⟨returned,rfl,current.original.reindex rootRow (fun c member _ => cover c member),
    current.retained.reindex rootRow (fun c member _ => cover c member),?_,?_,
    current.sources.restrict (RowsFrom.of_eq rows) cover,gram,scan,blockPos,closed,opened,
    atScan,whites,afterState,afterPending,coupled,surface,trace⟩
  · intro c member
    rw [rootWidth]
    exact current.marks c (cover c member)
  · intro level above belowTop
    let former : Fin before.indents.size := ⟨level.val,by have := level.isLt; simpa only [rows] using this⟩
    have row : after.indents[level]=before.indents[former] := by simp only [rows]; rfl
    rw [row]
    exact current.outer former above (by simpa only [rows] using belowTop)

lemma OriginalSequenceImplicitValue.actual_leaf {start rootSlot : SurfPos} {prior events : List Event}
    {before prep after : ScannerState} {root : Fin before.indents.size} {ch : Char}
    (current : OriginalSequenceImplicitValue start prior events before root rootSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before=.ok (some (prep,ch))) (block : prep.inFlow=false)
    (amp : ch≠'&') (alias : ch≠'*') (tag : ch≠'!') (literal : ch≠'|') (folded : ch≠'>')
    (raw : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives:=false,documentEverStarted:=true} else prep) ch=.ok after)
    (proper : before.currentIndent<(prep.col:Int)) :
    ∃ returned : Fin after.indents.size,returned.val=root.val ∧
      OriginalSequenceMapCompleted start prior events after returned rootSlot := by
  simpa only [List.append_nil] using current.actual_leaf_with_key_events bundle walk block amp alias tag literal folded raw proper

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
