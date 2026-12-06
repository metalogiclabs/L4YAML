module
public import FrozenRootQuestion
public import RebuiltValuePack
public import RightOpeningMetadata
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.SerializationWellFormed

/- A shared source with a real assurance prefix. Mapping entry history is
   still nil here; prior is linked to the current T state's events rather
   than an independent scanner register. Universal production is not claimed. -/
def PrefixedQuestionProduced (start : SurfPos) (prior : List Event) (sc : ScannerState) : Prop :=
  MapQuestionFrame start sc ∧ MappingSources start sc ∧
    ∃ (question slot : SurfPos) (child : Fin sc.indents.size),
      child.val = sc.indents.size-1 ∧ question.col = width sc child ∧
      GLit '?' question slot ∧ ScannerSurfCorr sc slot ∧
      MapSource start question sc child ∧ ParentSlot start slot sc child ∧
      (∀ e events, TCompactMap (width sc child) question e events →
        TLYamlStream start e (prior ++ events)) ∧
      TMapPrefix (width sc child) question question [] ∧
      ∃ block closed openEvents,
        DocBridge.TSLYamlStream start sc block closed openEvents [] ∧
        StreamBridge.TPendingNode start sc false block slot closed openEvents [] ∧
        closed ++ openEvents = prior

lemma prefixed_matched_question_push {start block p question : SurfPos}
    {before after : ScannerState} {closed openEvents prior : List Event}
    {oldParent : Fin before.indents.size} {parent child : Fin after.indents.size}
    (family : MappingSources start before)
    (original : ParentSlot start p before oldParent ∨ SeqSlot start p before oldParent)
    (state : DocBridge.TSLYamlStream start before block closed openEvents [])
    (coupled : closed ++ openEvents = prior)
    (corr : ScannerSurfCorr before question) (peek : before.peek? = some '?')
    (noFlow : before.inFlow = false)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (nic : before.needIndentCheck = false)
    (dispatch : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (push : before.currentIndent < (before.col : Int))
    (sameParent : parent.val = oldParent.val) (newChild : child.val = before.indents.size)
    (adjacent : child.val = parent.val+1)
    (opening : MapOpening after parent child p question)
    (traceContext : ∀ e events, TCompactMap question.col question e events →
      TLYamlStream start e (prior ++ events)) : PrefixedQuestionProduced start prior after := by
  have scanned := dispatchBlock_question_scanKey dispatch
  have size := scanKey_push_size noFlow scanned push
  obtain ⟨sources,slot,token,atSlot,source,parentSource⟩ :=
    question_push_sources family original corr peek noFlow dispatch slots base mono
      push sameParent newChild adjacent opening
  have row : after.indents[child] = {column := (before.col : Int),isSequence := false} := by
    have found : after.indents[child.val]? =
        some {column := (before.col : Int),isSequence := false} := by
      rw [newChild,scanKey_indents noFlow scanned]
      unfold pushMappingIndent
      simp [push,ScannerState.emit]
    rw [Array.getElem?_eq_getElem child.isLt] at found
    exact Option.some.inj found
  have widthEq : width after child = question.col := by
    simp only [width,row,Int.toNat_natCast]
    exact corr.col_eq.symm
  have floor : IndentFloor after (question.col+1) := by
    refine ⟨(scanKey_needIndentCheck noFlow scanned).trans nic,?_⟩
    have lower := scanKey_col_le_currentIndent noFlow scanned
    have column := corr.col_eq
    unfold minContentIndentOf
    omega
  have next := dispatchBlock_question_next noFlow peek dispatch
  have context : ∀ e events, TCompactMap question.col question e events →
      TLYamlStream start e (prior ++ events) := by simpa using traceContext
  have frame := mapQuestionFrame_of_step state corr peek noFlow slots base
    (Int.le_of_lt push) dispatch context (TStar.nil question) (by simpa using coupled) floor next
  obtain ⟨traceSlot,_,traceCorr,traceState,tracePending⟩ :=
    question_step_from_history state corr peek dispatch context (TStar.nil question) (by simpa using coupled) floor next
  obtain rfl := ScannerSurfCorr_unique traceCorr atSlot
  exact ⟨frame,sources,question,traceSlot,child,(by omega),widthEq.symm,token,atSlot,
    source,parentSource,(fun e events body => traceContext e events (widthEq ▸ body)),
    TStar.nil _,block,closed,openEvents,traceState,tracePending,coupled⟩


def PrefixedQuestion (start question slot : SurfPos) (prior : List Event) (sc : ScannerState) : Prop :=
  MappingSources start sc ∧
    ∃ level : Fin sc.indents.size,
      level.val = sc.indents.size-1 ∧ question.col = width sc level ∧
      GLit '?' question slot ∧ sc.indents[level].isSequence = false ∧
      width sc level ∈ L4YAML.Proofs.RegisterWitness.markedCols sc ∧
      MapSource start question sc level ∧ ParentSlot start slot sc level ∧
      (∀ e events, TCompactMap (width sc level) question e events → TLYamlStream start e (prior ++ events)) ∧
      TMapPrefix (width sc level) question question []

lemma PrefixedQuestion.of_produced {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (produced : PrefixedQuestionProduced start prior sc) :
    ∃ question slot, L4YAML.Proofs.CouplingBridge.ScannerSurfCorr sc slot ∧
      PrefixedQuestion start question slot prior sc := by
  obtain ⟨frame,family,q,slot,level,top,column,lit,corr,source,parent,trace,history,_⟩ := produced
  exact ⟨q,slot,corr,family,level,top,column,lit,question_frame_kind frame top,
    question_frame_mark frame top,source,parent,trace,history⟩

lemma PrefixedQuestion.transport {start question slot : SurfPos} {prior : List Event} {before after : ScannerState}
    (frozen : PrefixedQuestion start question slot prior before)
    (indents : after.indents = before.indents) (marks : after.pendingKeys = before.pendingKeys) :
    PrefixedQuestion start question slot prior after := by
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
lemma PrefixedQuestion.flow_dispatch {start question slot : SurfPos} {prior : List Event} {before after : ScannerState} {c : Char}
    (frozen : PrefixedQuestion start question slot prior before)
    (step : scanNextToken_dispatchFlowIndicators before c = .ok (some after)) :
    PrefixedQuestion start question slot prior after :=
  frozen.transport (L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents step)
    (L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys step)

/-- Every actual inside-flow step, including the outer close, keeps the
    original question, own S slot and matching whole-map T source together. -/
lemma PrefixedQuestion.flow_step {start question slot : SurfPos} {prior : List Event} {before after : ScannerState}
    (frozen : PrefixedQuestion start question slot prior before) (flow : before.inFlow = true)
    (step : scanNextToken before = .ok (some after)) : PrefixedQuestion start question slot prior after :=
  frozen.transport (L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after flow step)
    (flow_step_pendingKeys before after flow step)

/-- A completed key rebuilds the original question's certificate directly
    from the retained source, not from a later explicit-key register. The
    actual flow-to-key syntax producer is still a separate obligation. -/
lemma PrefixedQuestion.key_owner {start question slot : SurfPos} {prior : List Event} {sc : ScannerState}
    (frozen : PrefixedQuestion start question slot prior sc) :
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
lemma prefixed_question_freeze_of_open {start : SurfPos} {prior : List Event} {before prep after : ScannerState} {c : Char}
    (produced : PrefixedQuestionProduced start prior before)
    (step : scanNextToken before = .ok (some after))
    (zero : before.flowLevel = 0) (opened : 1 ≤ after.flowLevel)
    (walk : scanNextToken_preprocess before = .ok (some (prep,c)))
    (right : before.currentIndent < (prep.col : Int)) :
    ∃ question slot, L4YAML.Proofs.CouplingBridge.ScannerSurfCorr before slot ∧
      PrefixedQuestion start question slot prior after := by
  have keyTop : before.explicitKeyCol ≤ before.currentIndent := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,keyAt,_⟩ := produced.1
    exact Int.le_of_eq keyAt
  have arrays := preprocess_arrays_of_right walk keyTop right
  obtain ⟨q,slot,corr,frozen⟩ := PrefixedQuestion.of_produced produced
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have indents : active.indents = before.indents := by dsimp [active]; split <;> exact arrays.1
  have marks : active.pendingKeys = before.pendingKeys := by dsimp [active]; split <;> exact arrays.2
  exact ⟨q,slot,corr,(frozen.transport indents marks).flow_dispatch
    (flow_open_dispatch_of_next step zero opened walk)⟩


end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
