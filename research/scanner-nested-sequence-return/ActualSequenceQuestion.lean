import SequenceMapTraceSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
/-- Keep the actual first question and child row as explicit indices;
existential erasure here would disconnect the outer resumption context. -/
structure QuestionTraceAt (start : SurfPos) (prior : List Event) (sc : ScannerState)
    (first : SurfPos) (child : Fin sc.indents.size) : Prop where
  phase : QuestionSourcePairs start prior sc
  top : child.val = sc.indents.size-1
  column : first.col = width sc child
  origin : ∃ slot, GLit '?' first slot ∧ ScannerSurfCorr sc slot ∧
    MapSourcePair start first prior sc child ∧ MapTraceRetain start first prior sc child

lemma QuestionTraceAt.to_origins {start first : SurfPos} {prior : List Event}
    {sc : ScannerState} {child : Fin sc.indents.size}
    (current : QuestionTraceAt start prior sc first child) : QuestionTraceOrigins start prior sc := by
  obtain ⟨slot,token,corr,source,retained⟩ := current.origin
  exact ⟨current.phase,first,slot,child,current.top,current.column,token,corr,source,retained⟩

lemma paired_sequence_question_push_at {start slot question blockPos : SurfPos} {prior closed opened : List Event}
    {before after : ScannerState} {oldParent : Fin before.indents.size}
    {parent child : Fin after.indents.size}
    (sources : MappingSourcePairs start before)
    (original : SeqSlotPair start slot prior before oldParent)
    (retained : SeqTraceRetain start slot prior before oldParent)
    (state : DocBridge.TSLYamlStream start before blockPos closed opened [])
    (coupled : closed ++ opened = prior)
    (corr : ScannerSurfCorr before question) (peek : before.peek? = some '?')
    (block : before.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (nic : before.needIndentCheck = false)
    (push : before.currentIndent < (before.col : Int))
    (sameParent : parent.val = oldParent.val) (newChild : child.val = before.indents.size)
    (adjacent : child.val = parent.val+1)
    (opening : MapOpening after parent child slot question) :
    QuestionTraceAt start prior after question child := by
  have step := dispatchBlock_question_scanKey dispatch
  have afterMono := L4YAML.Proofs.IndentStackMono.scanKey_mono block step mono base
  have lower := row_le_top mono base oldParent
  have positive := original.surface.nonnegative
  have proper : width before oldParent < before.col := by unfold width; omega
  have source := SeqSlotPair.map_child_source
    (original.scanKey block step slots base (Int.le_of_lt push) sameParent proper)
    opening afterMono adjacent
  have size := scanKey_push_size block step push
  have row : after.indents[child] = {column := (before.col : Int),isSequence := false} := by
    have found : after.indents[child.val]? = some {column := (before.col : Int),isSequence := false} := by
      rw [newChild,L4YAML.Proofs.PreprocessIndentStable.scanKey_indents block step]
      unfold pushMappingIndent
      simp [push,ScannerState.emit]
    rw [Array.getElem?_eq_getElem child.isLt] at found
    exact Option.some.inj found
  have kind : after.indents[child].isSequence = false := by rw [row]
  have widths : width after child = question.col := by
    simp only [width,row,Int.toNat_natCast]
    exact corr.col_eq.symm
  have family : MappingSourcePairs start after := by
    intro level nonnegative mapping
    by_cases old : level.val < before.indents.size
    · exact sources.scanKey_old block step slots base mono (Int.le_of_lt push) level old nonnegative mapping
    · have same : level = child := Fin.ext (by have := level.isLt; omega)
      subst level
      exact ⟨question,prior,source⟩
  obtain ⟨value,token,afterCorr⟩ := dispatchBlockKey_full_prod before question corr peek dispatch
  have parentSource := source.surface.question kind (GStar.nil _) token
  have context : ∀ e events, TCompactMap question.col question e events →
      TLYamlStream start e (prior ++ events) :=
    fun e events body => source.trace e events (widths.symm ▸ body)
  have floor : IndentFloor after (question.col+1) := by
    refine ⟨(scanKey_needIndentCheck block step).trans nic,?_⟩
    have bound := scanKey_col_le_currentIndent block step
    have column := corr.col_eq
    unfold minContentIndentOf
    omega
  have next := dispatchBlock_question_next block peek dispatch
  have frame := mapQuestionFrame_of_step state corr peek block slots base (Int.le_of_lt push)
    dispatch context (TStar.nil question) (by simpa using coupled) floor next
  obtain ⟨traceValue,_,traceCorr,traceState,tracePending⟩ := question_step_from_history
    state corr peek dispatch context (TStar.nil question) (by simpa using coupled) floor next
  have same : traceValue = value := ScannerSurfCorr_unique traceCorr afterCorr
  subst traceValue
  have phase : QuestionSourcePairs start prior after := ⟨⟨frame,family.surface,question,value,child,(by omega),widths.symm,token,afterCorr,
    source.surface,parentSource,source.trace,TStar.nil _,blockPos,closed,opened,traceState,tracePending,coupled⟩,
    family,next,scanKey_offerPred step,(scanKey_needIndentCheck block step).trans nic⟩

  have parentRetained := retained.scanKey block step slots base (Int.le_of_lt push) sameParent proper
  have childRetained := parentRetained.map opening afterMono adjacent
  exact ⟨phase,(by omega),widths.symm,value,token,afterCorr,source,childRetained⟩

lemma paired_sequence_question_push {start slot question blockPos : SurfPos} {prior closed opened : List Event}
    {before after : ScannerState} {oldParent : Fin before.indents.size}
    {parent child : Fin after.indents.size}
    (sources : MappingSourcePairs start before)
    (original : SeqSlotPair start slot prior before oldParent)
    (retained : SeqTraceRetain start slot prior before oldParent)
    (state : DocBridge.TSLYamlStream start before blockPos closed opened [])
    (coupled : closed ++ opened = prior)
    (corr : ScannerSurfCorr before question) (peek : before.peek? = some '?')
    (block : before.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (nic : before.needIndentCheck = false)
    (push : before.currentIndent < (before.col : Int))
    (sameParent : parent.val = oldParent.val) (newChild : child.val = before.indents.size)
    (adjacent : child.val = parent.val+1)
    (opening : MapOpening after parent child slot question) :
    QuestionTraceOrigins start prior after :=
  (paired_sequence_question_push_at sources original retained state coupled corr peek block dispatch slots base mono nic push sameParent newChild adjacent opening).to_origins

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
