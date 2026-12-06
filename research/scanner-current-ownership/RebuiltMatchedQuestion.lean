module
public import QuestionDispatchRoute
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable

/- Rebuild the nil-history matched question constructor. The before T
   whole-map context is an explicit input: the concrete fixture must
   derive it from its original outer source. This is not its universal
   production. No after source, Owner, frame or trace is assumed. -/
lemma rebuilt_matched_question_push {start block p question : SurfPos}
    {before after : ScannerState}
    {oldParent : Fin before.indents.size} {parent child : Fin after.indents.size}
    (family : MappingSources start before)
    (original : ParentSlot start p before oldParent ∨ SeqSlot start p before oldParent)
    (state : DocBridge.TSLYamlStream start before block [] [] [])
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
      TLYamlStream start e events) : RootQuestionProduced start after := by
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
      TLYamlStream start e ([] ++ events) := by simpa using traceContext
  have frame := mapQuestionFrame_of_step state corr peek noFlow slots base
    (Int.le_of_lt push) dispatch context (TStar.nil question) rfl floor next
  obtain ⟨traceSlot,_,traceCorr,traceState,tracePending⟩ :=
    question_step_from_history state corr peek dispatch context (TStar.nil question) rfl floor next
  obtain rfl := ScannerSurfCorr_unique traceCorr atSlot
  exact ⟨frame,sources,question,traceSlot,child,(by omega),widthEq.symm,token,atSlot,
    source,parentSource,(fun e events body => traceContext e events (widthEq ▸ body)),
    TStar.nil _,block,traceState,tracePending⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
