module
public import PrefixedQuestionSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.SerializationWellFormed

/-- A real question on the existing current mapping row consumes its
    before original source and matching T context. Completed history may
    already be folded into those sources. No new-row, after source, owner
    or desired question frame is a premise. -/
lemma matched_existing_question {start question block : SurfPos} {before after : ScannerState}
    {closed openEvents prior : List Event} {oldLevel : Fin before.indents.size}
    (family : MappingSources start before)
    (original : MapSource start question before oldLevel)
    (mapping : before.indents[oldLevel].isSequence = false)
    (top : oldLevel.val = before.indents.size-1)
    (state : DocBridge.TSLYamlStream start before block closed openEvents [])
    (coupled : closed ++ openEvents = prior)
    (corr : ScannerSurfCorr before question) (peek : before.peek? = some '?')
    (noFlow : before.inFlow = false)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (nic : before.needIndentCheck = false)
    (atTop : before.currentIndent = (before.col : Int))
    (dispatch : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (context : ∀ e events, TCompactMap question.col question e events →
      TLYamlStream start e (prior ++ events)) : PrefixedQuestionProduced start prior after := by
  have scanned := dispatchBlock_question_scanKey dispatch
  have arrays : after.indents = before.indents := by
    rw [scanKey_indents noFlow scanned]
    unfold pushMappingIndent
    simp [atTop]
  let level : Fin after.indents.size := ⟨oldLevel.val,by rw [arrays]; exact oldLevel.isLt⟩
  have row : after.indents[level] = before.indents[oldLevel] := by simp only [arrays]; rfl
  have current := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last base.size_pos
  have currentRow : before.currentIndent = before.indents[oldLevel].column := by
    change before.currentIndent = before.indents[oldLevel.val].column
    simpa only [top] using current
  have oldWidth : width before oldLevel = before.col := by
    have positive := original.nonnegative
    unfold width
    omega
  have widths : width after level = question.col := by
    simp only [width,row]
    exact oldWidth.trans corr.col_eq.symm
  have sources := family.scanKey_noPush noFlow scanned slots base mono atTop
  have source := original.scanKey noFlow scanned slots base (Int.le_of_eq atTop)
    (show level.val = oldLevel.val from rfl) (Nat.le_of_eq oldWidth)
  obtain ⟨slot,token,atSlot⟩ := dispatchBlockKey_full_prod before question corr peek dispatch
  have parent : ParentSlot start slot after level :=
    source.question (by simpa only [row] using mapping) (GStar.nil _) token
  have floor : IndentFloor after (question.col+1) := by
    refine ⟨(scanKey_needIndentCheck noFlow scanned).trans nic,?_⟩
    have lower := scanKey_col_le_currentIndent noFlow scanned
    have column := corr.col_eq
    unfold minContentIndentOf
    omega
  have next := dispatchBlock_question_next noFlow peek dispatch
  have frame := mapQuestionFrame_of_step state corr peek noFlow slots base
    (Int.le_of_eq atTop) dispatch context (TStar.nil question) (by simpa using coupled) floor next
  obtain ⟨traceSlot,_,traceCorr,traceState,tracePending⟩ :=
    question_step_from_history state corr peek dispatch context (TStar.nil question) (by simpa using coupled) floor next
  have same : traceSlot = slot := ScannerSurfCorr_unique traceCorr atSlot
  subst traceSlot
  have afterTop : level.val = after.indents.size-1 := by
    change oldLevel.val = after.indents.size-1
    simpa only [arrays] using top
  exact ⟨frame,sources,question,slot,level,afterTop,widths.symm,token,atSlot,source,parent,
    (fun e events body => context e events (widths ▸ body)),TStar.nil _,block,closed,openEvents,
    traceState,tracePending,coupled⟩
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
