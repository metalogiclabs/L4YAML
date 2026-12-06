module
public import PrefixedQuestionSource
public import FlowKeyFromClose
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable StreamBridge
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed

/- Fresh reconstruction of the first mapping entry with an actual assurance-prefix question
   phase. It retains the actual proper-ancestor domain, which may be empty.
   Producing this phase at every reachable opening remains a separate debt. -/
def PrefixedQuestionFlow (start question slot opening : SurfPos) (prior : List Event) (sc : ScannerState) : Prop :=
  1 ≤ sc.flowLevel ∧ PrefixedQuestion start question slot prior sc ∧
  SSeparate (question.col+1) .flowOut slot opening ∧
  FlowAt start opening (question.col+1) prior sc

lemma PrefixedQuestion.actual_floor {start question slot : SurfPos} {prior : List Event} {sc : ScannerState}
    (frozen : PrefixedQuestion start question slot prior sc) :
    question.col+1 ≤ minContentIndentOf sc := by
  obtain ⟨_,level,top,column,_,_,_,_,parent,_⟩ := frozen
  have current := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last
    (show 0 < sc.indents.size by have := level.isLt; omega)
  have currentRow : sc.currentIndent = sc.indents[level].column := by
    change sc.currentIndent = sc.indents[level.val].column
    simpa only [top] using current
  have nonnegative := parent.nonnegative
  have widthEq : question.col = sc.currentIndent.toNat := by
    simpa only [width,← currentRow] using column
  have currentNonnegative : 0 ≤ sc.currentIndent := by
    rw [currentRow]
    exact nonnegative
  unfold minContentIndentOf
  omega

/- Reframe a real aligned flow using the original question's whole-map
   continuation. The route floor is derived from its actual current row;
   no externally supplied key or after-state owner is accepted. -/
lemma PrefixedQuestionFlow.of_aligned {start question slot opening : SurfPos} {prior : List Event}
    {sc : ScannerState} {oldFloor : Nat}
    (positive : 1 ≤ sc.flowLevel)
    (frozen : PrefixedQuestion start question slot prior sc)
    (separation : SSeparate (question.col+1) .flowOut slot opening)
    (aligned : FlowAt start opening oldFloor prior sc) :
    PrefixedQuestionFlow start question slot opening prior sc := by
  have floor := frozen.actual_floor
  have route : FlowRoute start opening (question.col+1) prior := by
    obtain ⟨_,level,_,column,lit,_,_,_,_,trace,_⟩ := frozen
    intro ending events content e comments
    have key : TBlockIndented question.col .blockOut slot e events :=
      .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ separation
        (.content _ _ _ _ _ content) comments)
    have body : TCompactMap question.col question e events := by
      simpa using TCompactMap.mk _ _ _ _ _ _
        (.explicitEmpty _ _ _ _ _ lit key) (.nil _ _)
    simpa only [List.nil_append] using trace e events (column ▸ body)
  obtain ⟨g,b,f,s,bt,ec,eo,ev,stream,stack,flow,corr,inside,coupling,bundle,closed,_,prefixEq,_⟩ := aligned
  exact ⟨positive,frozen,separation,g,b,f,s,bt,ec,eo,ev,stream,stack,flow,corr,
    inside,coupling,bundle,closed,route,prefixEq,floor⟩

lemma PrefixedQuestionFlow.step {start question slot opening : SurfPos} {prior : List Event}
    {before after : ScannerState}
    (phase : PrefixedQuestionFlow start question slot opening prior before)
    (step : scanNextToken before = .ok (some after)) (positive : 1 ≤ after.flowLevel) :
    PrefixedQuestionFlow start question slot opening prior after := by
  obtain ⟨flow,frozen,separation,aligned⟩ := phase
  have inFlow : before.inFlow = true :=
    inFlow_of_flowLevel_eq (show before.flowLevel = (before.flowLevel-1)+1 by omega)
  exact ⟨positive,frozen.flow_step inFlow step,separation,(aligned.step step flow).1 positive⟩

lemma PrefixedQuestionFlow.close {start question slot opening : SurfPos} {prior : List Event}
    {before after : ScannerState}
    (phase : PrefixedQuestionFlow start question slot opening prior before)
    (step : scanNextToken before = .ok (some after)) (zero : after.flowLevel = 0) :
    Depth0 start after ∧ ∃ gram events, ScannerSurfCorr after gram ∧
      (∀ e, SSLComments gram e → SBlockIndented question.col .blockOut slot e) ∧
      (∀ e, SSLComments gram e → TBlockIndented question.col .blockOut slot e events) ∧
      Owner start gram after question.col ∧
      goOut after.tokens.toList [] = (prior ++ events,[]) := by
  obtain ⟨flow,frozen,separation,aligned⟩ := phase
  have inFlow : before.inFlow = true :=
    inFlow_of_flowLevel_eq (show before.flowLevel = (before.flowLevel-1)+1 by omega)
  have current := frozen.flow_step inFlow step
  obtain ⟨depth,closed⟩ := (aligned.step step flow).2 zero
  obtain ⟨gram,events,corr,key,traceKey,coupling⟩ :=
    closed.key_source separation current.actual_floor
  obtain ⟨level,_,column,makeOwner⟩ := current.key_owner
  have owner : Owner start gram after question.col := by
    rw [column]
    exact makeOwner gram (column ▸ key)
  exact ⟨depth,gram,events,corr,key,traceKey,owner,by simpa using coupling⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
