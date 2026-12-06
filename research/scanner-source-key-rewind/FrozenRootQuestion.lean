module
public import QuestionDispatchRoute
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.StreamAccum

/-- The matched first-root question source, frozen at the actual current
    row. Original question/slot positions are parameters preserved by every
    transition; they are not hidden in unrelated existentials. The live
    cursor/register/event accumulator is intentionally not
    retained here. This is a semantic component, not full BF: FlowInv must
    supply the current flow syntax and actual event coupling. -/
def FrozenRootQuestion (start question slot : SurfPos) (sc : ScannerState) : Prop :=
  MappingSources start sc ∧
    ∃ level : Fin sc.indents.size,
      level.val = sc.indents.size-1 ∧ question.col = width sc level ∧
      GLit '?' question slot ∧ sc.indents[level].isSequence = false ∧
      width sc level ∈ L4YAML.Proofs.RegisterWitness.markedCols sc ∧
      MapSource start question sc level ∧ ParentSlot start slot sc level ∧
      (∀ e events, TCompactMap (width sc level) question e events → TLYamlStream start e events) ∧
      TMapPrefix (width sc level) question question []

lemma FrozenRootQuestion.of_produced {start : SurfPos} {sc : ScannerState}
    (produced : RootQuestionProduced start sc) :
    ∃ question slot, L4YAML.Proofs.CouplingBridge.ScannerSurfCorr sc slot ∧
      FrozenRootQuestion start question slot sc := by
  obtain ⟨frame,family,q,slot,level,top,column,lit,corr,source,parent,trace,history,_⟩ := produced
  exact ⟨q,slot,corr,family,level,top,column,lit,question_frame_kind frame top,
    question_frame_mark frame top,source,parent,trace,history⟩

lemma FrozenRootQuestion.transport {start question slot : SurfPos} {before after : ScannerState}
    (frozen : FrozenRootQuestion start question slot before)
    (indents : after.indents = before.indents) (marks : after.pendingKeys = before.pendingKeys) :
    FrozenRootQuestion start question slot after := by
  obtain ⟨family,level,top,column,lit,kind,marked,source,parent,trace,history⟩ := frozen
  have allMarks : L4YAML.Proofs.RegisterWitness.markedCols after =
      L4YAML.Proofs.RegisterWitness.markedCols before := by
    simp only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,indents,marks]
  have bound : level.val < after.indents.size := by simpa only [indents] using level.isLt
  let current : Fin after.indents.size := ⟨level.val,bound⟩
  have row : after.indents[current] = before.indents[level] := by simp only [indents]; rfl
  have widths : width after current = width before level := by simp only [width,row]
  refine ⟨family.transport indents (fun _ member => allMarks ▸ member),current,?_,
    column.trans widths.symm,lit,by simpa only [row] using kind,?_,
    source.reindex row (fun _ member _ => allMarks ▸ member),
    parent.reindex row (fun _ member _ => allMarks ▸ member),?_,?_⟩
  · change level.val = after.indents.size-1
    simpa only [indents] using top
  · simpa only [widths,allMarks] using marked
  · intro e events body
    exact trace e events (widths ▸ body)
  · simpa only [widths] using history

/-- Actual raw flow dispatch preserves this matched original source. -/
lemma FrozenRootQuestion.flow_dispatch {start question slot : SurfPos} {before after : ScannerState} {c : Char}
    (frozen : FrozenRootQuestion start question slot before)
    (step : scanNextToken_dispatchFlowIndicators before c = .ok (some after)) :
    FrozenRootQuestion start question slot after :=
  frozen.transport (L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents step)
    (L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys step)

/-- Every actual inside-flow step, including the outer close, keeps the
    original question, own S slot and matching whole-map T source together. -/
lemma FrozenRootQuestion.flow_step {start question slot : SurfPos} {before after : ScannerState}
    (frozen : FrozenRootQuestion start question slot before) (flow : before.inFlow = true)
    (step : scanNextToken before = .ok (some after)) : FrozenRootQuestion start question slot after :=
  frozen.transport (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after flow step)
    (flow_step_pendingKeys before after flow step)

/-- A completed key rebuilds the original question's certificate directly
    from the retained source, not from a later explicit-key register. The
    actual flow-to-key syntax producer is still a separate obligation. -/
lemma FrozenRootQuestion.key_owner {start question slot : SurfPos} {sc : ScannerState}
    (frozen : FrozenRootQuestion start question slot sc) :
    ∃ level : Fin sc.indents.size,
      GLit '?' question slot ∧ question.col = width sc level ∧
      (∀ gram, (∀ e, SSLComments gram e → SBlockIndented (width sc level) .blockOut slot e) →
        Owner start gram sc (width sc level)) := by
  obtain ⟨_,level,_,column,lit,_,_,source,_⟩ := frozen
  refine ⟨level,lit,column,?_⟩
  intro gram key
  refine ⟨question,slot,lit,key,?_,?_⟩
  · intro v entry e tail
    exact source.complete e (.mk _ _ _ _ entry tail)
  · intro older marked below v entry e tail
    exact source.resume e (.mk _ _ _ _ entry tail) older marked below
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
