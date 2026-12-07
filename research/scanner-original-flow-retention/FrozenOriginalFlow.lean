import QuestionTraceOrigins
import AcceptedFlowClose
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The actual question/row and the SAME original S/T continuation and
recursive ancestor certificate. No copied stack or nil-history condition. -/
structure FrozenOriginalQuestion (start question slot : SurfPos) (prior : List Event)
    (sc : ScannerState) : Prop where
  origin : ∃ level : Fin sc.indents.size,
    level.val = sc.indents.size-1 ∧ question.col = width sc level ∧
    GLit '?' question slot ∧ sc.indents[level].isSequence = false ∧
    ParentSlotPair start slot prior sc level ∧ ParentTraceRetain start slot prior sc level

lemma FrozenOriginalQuestion.transport {start question slot : SurfPos} {prior : List Event}
    {before after : ScannerState} (original : FrozenOriginalQuestion start question slot prior before)
    (rows : after.indents = before.indents) (marks : after.pendingKeys = before.pendingKeys) :
    FrozenOriginalQuestion start question slot prior after := by
  obtain ⟨old,top,column,token,mapping,source,retained⟩ := original.origin
  let level : Fin after.indents.size := ⟨old.val,by rw [rows]; exact old.isLt⟩
  have row : after.indents[level] = before.indents[old] := by simp only [rows]; rfl
  have widths : width after level = width before old := by simp only [width,row]
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,rows,marks]
      using (fun (c : Nat) (member : c ∈ L4YAML.Proofs.RegisterWitness.markedCols before) => member)
  exact ⟨level,(by change old.val = after.indents.size-1; simpa only [rows] using top),
    column.trans widths.symm,token,(by simpa only [row] using mapping),
    source.reindex row (fun c member _ => cover c member),
    retained.reindex row (fun c member _ => cover c member)⟩

lemma FrozenOriginalQuestion.flow_step {start question slot : SurfPos} {prior : List Event}
    {before after : ScannerState} (original : FrozenOriginalQuestion start question slot prior before)
    (positive : 1 ≤ before.flowLevel) (step : scanNextToken before = .ok (some after)) :
    FrozenOriginalQuestion start question slot prior after := by
  have flow := inFlow_of_flowLevel_eq (show before.flowLevel = (before.flowLevel-1)+1 by omega)
  exact original.transport
    (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after flow step)
    (flow_step_pendingKeys before after flow step)

lemma FrozenOriginalQuestion.floor {start question slot : SurfPos} {prior : List Event}
    {sc : ScannerState} (original : FrozenOriginalQuestion start question slot prior sc) :
    question.col+1 ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc := by
  obtain ⟨level,top,column,_,_,source,_⟩ := original.origin
  have positive : 0 < sc.indents.size := by have := level.isLt; omega
  have current : sc.currentIndent = sc.indents[level].column := by
    change sc.currentIndent = sc.indents[level.val].column
    simpa only [top] using L4YAML.Proofs.IndentStackMono.currentIndent_eq_last positive
  have nonnegative := source.surface.nonnegative
  unfold width at column
  unfold L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf
  omega

lemma FrozenOriginalQuestion.of_current {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : QuestionTraceOrigins start prior sc) :
    ∃ question slot, ScannerSurfCorr sc slot ∧ FrozenOriginalQuestion start question slot prior sc := by
  obtain ⟨question,slot,level,top,column,token,corr,_,parent,retained⟩ := phase.parent
  exact ⟨question,slot,corr,level,top,column,token,question_frame_kind phase.phase.produced.1 top,parent,retained⟩

/-- All actual flow syntax and event coupling, with the matched original
return certificate frozen only at the actual current row. -/
structure OriginalQuestionFlow (start : SurfPos) (prior : List Event) (sc : ScannerState) : Prop where
  active : ∃ question slot opening,
    1 ≤ sc.flowLevel ∧ FrozenOriginalQuestion start question slot prior sc ∧
    SSeparate (question.col+1) .flowOut slot opening ∧ FlowAt start opening (question.col+1) prior sc

lemma OriginalQuestionFlow.step {start : SurfPos} {prior : List Event} {before after : ScannerState}
    (phase : OriginalQuestionFlow start prior before) (step : scanNextToken before = .ok (some after))
    (positive : 1 ≤ after.flowLevel) : OriginalQuestionFlow start prior after := by
  obtain ⟨question,slot,opening,flow,original,separation,aligned⟩ := phase.active
  exact ⟨question,slot,opening,positive,original.flow_step flow step,separation,(aligned.step step flow).1 positive⟩

/-- The real outer close produces BOTH original S/T owners at EVERY live
mark,including arbitrary nonempty proper-ancestor domains. It also yields
actual Depth0 and exact event coupling. No completed key/owner input. -/
lemma OriginalQuestionFlow.close {start : SurfPos} {prior : List Event} {before after : ScannerState}
    (phase : OriginalQuestionFlow start prior before) (step : scanNextToken before = .ok (some after))
    (zero : after.flowLevel = 0) :
    Depth0 start after ∧ ∃ gram events, ScannerSurfCorr after gram ∧
      (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
        Owner start gram after c ∧ TraceOwner start gram (prior++events) after c) ∧
      goOut after.tokens.toList [] = (prior++events,[]) := by
  obtain ⟨question,slot,opening,flow,original,separation,aligned⟩ := phase.active
  have kept := original.flow_step flow step
  obtain ⟨depth,closed⟩ := (aligned.step step flow).2 zero
  obtain ⟨level,top,column,token,mapping,source,retained⟩ := kept.origin
  obtain ⟨gram,events,corr,keyS,keyT,coupled⟩ := closed.key_source separation kept.floor
  have bound := marked_le_top_row depth.2.2.mono top
  refine ⟨depth,gram,events,corr,?_,coupled⟩
  intro c marked
  have owner : TraceOwner start gram (prior++events) after c := retained gram after events
    (fun _ member _ => member) (fun ending comments => by
      simpa only [Fill,TraceFill,mapping,Bool.false_eq_true,↓reduceIte,← column]
        using And.intro (keyS ending comments) (keyT ending comments)) c marked (bound c marked)
  exact ⟨owner.surface,owner⟩

lemma OriginalQuestionFlow.close_path {start : SurfPos} {prior : List Event} {before after : ScannerState}
    (phase : OriginalQuestionFlow start prior before) (path : FlowClosePath before after) :
    Depth0 start after ∧ ∃ gram events, ScannerSurfCorr after gram ∧
      (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
        Owner start gram after c ∧ TraceOwner start gram (prior++events) after c) ∧
      goOut after.tokens.toList [] = (prior++events,[]) := by
  induction path with
  | close step zero => exact phase.close step zero
  | step step positive rest ih => exact ih (phase.step step positive)

/-- The actual first-close path freezes only the original rows/marks,
not the cursor,event accumulator or inner flow syntax. -/
lemma flow_close_original_rows {before after : ScannerState} (positive : 1 ≤ before.flowLevel)
    (path : FlowClosePath before after) :
    after.indents = before.indents ∧ after.pendingKeys = before.pendingKeys := by
  induction path with
  | @close before after step zero =>
    have flow := inFlow_of_flowLevel_eq (show before.flowLevel = (before.flowLevel-1)+1 by omega)
    exact ⟨L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after flow step,
      flow_step_pendingKeys before after flow step⟩
  | @step before next after step nextPositive rest ih =>
    have flow := inFlow_of_flowLevel_eq (show before.flowLevel = (before.flowLevel-1)+1 by omega)
    obtain ⟨rows,marks⟩ := ih nextPositive
    exact ⟨rows.trans (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before next flow step),
      marks.trans (flow_step_pendingKeys before next flow step)⟩

/-- A real accepted suffix produces its first actual close and all
original S/T owners. No future grammar,completed key,original-owner or
flow length/budget assumption is introduced. -/
lemma OriginalQuestionFlow.accepted_close {start : SurfPos} {prior : List Event}
    {sc : ScannerState} {tokens : Array (Positioned YamlToken)}
    (phase : OriginalQuestionFlow start prior sc) (receipt : RunReceipt tokens sc) :
    ∃ closed, FlowClosePath sc closed ∧ RunReceipt tokens closed ∧ Depth0 start closed ∧
      L4YAML.Proofs.RegisterWitness.markedCols closed = L4YAML.Proofs.RegisterWitness.markedCols sc ∧
      ∃ gram events, ScannerSurfCorr closed gram ∧
        (∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols closed,
          Owner start gram closed c ∧ TraceOwner start gram (prior++events) closed c) ∧
        goOut closed.tokens.toList [] = (prior++events,[]) := by
  obtain ⟨_,_,_,positive,_⟩ := phase.active
  obtain ⟨closed,path,future⟩ := receipt.first_flow_close positive
  obtain ⟨depth,gram,events,corr,owners,coupled⟩ := phase.close_path path
  obtain ⟨rows,marks⟩ := flow_close_original_rows positive path
  exact ⟨closed,path,future,depth,(by
    simp only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,rows,marks]),
    gram,events,corr,owners,coupled⟩

/-- Exact closeThenBlock.h_vpack consumer on an accepted actual flow
return,including every proper ancestor. Other block phases remain open. -/
lemma OriginalQuestionFlow.accepted_value_pack {start : SurfPos} {prior : List Event}
    {sc : ScannerState} {tokens : Array (Positioned YamlToken)}
    (phase : OriginalQuestionFlow start prior sc) (receipt : RunReceipt tokens sc) :
    ∃ closed, FlowClosePath sc closed ∧ RunReceipt tokens closed ∧ Depth0 start closed ∧
      ∃ gram, ScannerSurfCorr closed gram ∧
        ∃ ns : List Nat, L4YAML.Proofs.RegisterWitness.MarkedColsIn closed ns ∧
          ∀ nv ∈ ns, ∀ line ind value, SSLComments gram line → SIndent nv line ind → GLit ':' ind value →
            ∀ ending, SBlockIndented nv .blockOut value ending →
              ResumeFrames (SLYamlStream start) [L4YAML.Proofs.IndentStackCover.FrameLevel.map nv] ending := by
  obtain ⟨closed,path,future,depth,_,gram,_,corr,owners,_⟩ := phase.accepted_close receipt
  refine ⟨closed,path,future,depth,gram,corr,L4YAML.Proofs.RegisterWitness.markedCols closed,
    L4YAML.Proofs.RegisterWitness.MarkedColsIn.self closed,?_⟩
  intro nv marked line ind value comments indent colon ending node
  exact (owners nv marked).1.own_value_line line comments ind value indent colon ending node

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
