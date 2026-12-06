module
public import PrefixedQuestionSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.NodeProduction
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.SerializationWellFormed

/-- The first map under an original root-node route. Its real current marks
    exclude proper ancestors; no after-state source or owner is supplied. -/
lemma MapSource.of_root_slot {start nodeSlot land first : SurfPos} {sc : ScannerState}
    {level : Fin sc.indents.size}
    (nonnegative : 0 ≤ sc.indents[level].column)
    (noAncestor : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column < width sc level → False)
    (route : ∀ e, SBlockNode 0 .blockIn nodeSlot e → SLYamlStream start e)
    (comments : SSLComments nodeSlot land)
    (indent : SIndent (width sc level) land first) : MapSource start first sc level := by
  refine ⟨nonnegative,?_,?_,?_⟩
  · intro e body
    cases body with
    | mk _ _ _ _ entry tail =>
      have entries := SBlockMapEntries_of_compactTail indent entry tail
      exact route e (.blockMap 0 .blockIn (width sc level) nodeSlot nodeSlot land e
        (.none _) comments (by simpa only [Nat.zero_add] using entries))
  · intro e body column mark below
    exact (noAncestor column mark below).elim
  · intro gram future cover body column mark below
    exact (noAncestor column mark below).elim

lemma root_question_sources_from_slot {start nodeSlot land question : SurfPos} {before after : ScannerState}
    {child : Fin after.indents.size}
    (indents : before.indents = #[{column := -1,isSequence := false}])
    (marks : before.pendingKeys = #[none])
    (corr : ScannerSurfCorr before question) (peek : before.peek? = some '?')
    (block : before.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (route : ∀ e, SBlockNode 0 .blockIn nodeSlot e → SLYamlStream start e)
    (comments : SSLComments nodeSlot land)
    (indent : SIndent before.col land question) (childIndex : child.val = 1) :
    MappingSources start after ∧
      ∃ slot, GLit '?' question slot ∧ ScannerSurfCorr after slot ∧
        MapSource start question after child ∧ ParentSlot start slot after child := by
  have base : L4YAML.Proofs.IndentStackBase.SentinelBase before := by
    simp [L4YAML.Proofs.IndentStackBase.SentinelBase,indents]
  have mono : L4YAML.Proofs.IndentStackMono.Mono before := by
    simp [L4YAML.Proofs.IndentStackMono.Mono,L4YAML.Proofs.IndentStackMono.MonoArr,indents]
  have slots : L4YAML.Proofs.PendingKeySound.SlotsOk before := by
    refine ⟨by rw [marks,indents]; rfl,?_⟩
    intro i l marked
    rw [marks] at marked
    cases i <;> simp at marked
  have current : before.currentIndent = -1 := by simp [ScannerState.currentIndent,indents]
  have push : before.currentIndent < (before.col : Int) := by omega
  have step := dispatchBlock_question_scanKey dispatch
  have size := scanKey_push_size block step push
  have beforeSize : before.indents.size = 1 := by rw [indents]; rfl
  have actualRow : after.indents[child] = {column := (before.col : Int),isSequence := false} := by
    have found : after.indents[child.val]? = some {column := (before.col : Int),isSequence := false} := by
      rw [childIndex,L4YAML.Proofs.PreprocessIndentStable.scanKey_indents block step]
      unfold pushMappingIndent
      simp [push,ScannerState.emit,indents]
    rw [Array.getElem?_eq_getElem child.isLt] at found
    exact Option.some.inj found
  have widths : width after child = before.col := by simp only [width,actualRow,Int.toNat_natCast]
  have noMarks : L4YAML.Proofs.RegisterWitness.markedCols before = [] := by
    simp [L4YAML.Proofs.RegisterWitness.markedCols,marks]
  have cover := L4YAML.Proofs.RegisterWitness.scanKey_markedCols block step slots base (Int.le_of_lt push)
    (L4YAML.Proofs.RegisterWitness.MarkedColsIn.of_markedCols_nil noMarks)
  have source : MapSource start question after child :=
    .of_root_slot (by rw [actualRow]; simp)
      (by intro c mark below; have member := cover.mem mark; simp only [Int.toNat_natCast,List.mem_singleton] at member; rw [widths] at below; omega)
      route comments (by simpa only [widths] using indent)
  have emptyFamily : MappingSources start before := by
    intro level nonnegative _
    have bound : level.val < 1 := Nat.lt_of_lt_of_le level.isLt (Nat.le_of_eq beforeSize)
    have index : level.val = 0 := by omega
    have column : before.indents[level].column = -1 := by simp [indents,index]
    omega
  have family : MappingSources start after := by
    intro level nonnegative mapping
    by_cases old : level.val < before.indents.size
    · exact emptyFamily.scanKey_old block step slots base mono (Int.le_of_lt push) level old nonnegative mapping
    · have equal : level = child := Fin.ext (by have bound := level.isLt; omega)
      subst level
      exact ⟨question,source⟩
  obtain ⟨slot,token,afterCorr⟩ := dispatchBlockKey_full_prod _ question corr peek dispatch
  exact ⟨family,slot,token,afterCorr,source,source.question (by rw [actualRow]) (.nil _) token⟩


/-- Produce the paired first question from original S/T root-node slots.
    The assurance prefix is coupled to this before state. This constructor
    has no source, frame, history, or owner premise for the after state. -/
lemma prefixed_root_question_from_slot {start nodeSlot land question block : SurfPos}
    {before after : ScannerState} {closed openEvents prior : List Event}
    (indents : before.indents = #[{column := -1,isSequence := false}])
    (marks : before.pendingKeys = #[none])
    (state : DocBridge.TSLYamlStream start before block closed openEvents [])
    (coupled : closed ++ openEvents = prior)
    (corr : ScannerSurfCorr before question) (peek : before.peek? = some '?')
    (noFlow : before.inFlow = false) (nic : before.needIndentCheck = false)
    (dispatch : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (route : ∀ e, SBlockNode 0 .blockIn nodeSlot e → SLYamlStream start e)
    (trace : ∀ e events, TBlockNode 0 .blockIn nodeSlot e events →
      TLYamlStream start e (prior ++ events))
    (comments : SSLComments nodeSlot land) (indent : SIndent before.col land question) :
    PrefixedQuestionProduced start prior after := by
  have base : L4YAML.Proofs.IndentStackBase.SentinelBase before := by
    simp [L4YAML.Proofs.IndentStackBase.SentinelBase,indents]
  have slots : L4YAML.Proofs.PendingKeySound.SlotsOk before := by
    refine ⟨by rw [marks,indents]; rfl,?_⟩
    intro i l marked
    rw [marks] at marked
    cases i <;> simp at marked
  have current : before.currentIndent = -1 := by simp [ScannerState.currentIndent,indents]
  have push : before.currentIndent < (before.col : Int) := by omega
  have scanned := dispatchBlock_question_scanKey dispatch
  have size := scanKey_push_size noFlow scanned push
  have beforeSize : before.indents.size = 1 := by rw [indents]; rfl
  have childBound : 1 < after.indents.size := by omega
  let child : Fin after.indents.size := ⟨1,childBound⟩
  obtain ⟨family,slot,token,atSlot,source,parentSource⟩ := root_question_sources_from_slot
    indents marks corr peek noFlow dispatch route comments indent (show child.val = 1 from rfl)
  have row : after.indents[child] = {column := (before.col : Int),isSequence := false} := by
    have found : after.indents[1]? = some {column := (before.col : Int),isSequence := false} := by
      rw [scanKey_indents noFlow scanned]
      unfold pushMappingIndent
      simp [push,ScannerState.emit,indents]
    rw [Array.getElem?_eq_getElem childBound] at found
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
      TLYamlStream start e (prior ++ events) := by
    intro e events body
    exact trace e events (compactMap_to_blockNode (Nat.zero_le _) comments
      (corr.col_eq ▸ indent) body)
  have frame := mapQuestionFrame_of_step state corr peek noFlow slots base
    (Int.le_of_lt push) dispatch context (TStar.nil question) (by simpa using coupled) floor next
  obtain ⟨traceSlot,_,traceCorr,traceState,tracePending⟩ :=
    question_step_from_history state corr peek dispatch context (TStar.nil question) (by simpa using coupled) floor next
  obtain rfl := ScannerSurfCorr_unique traceCorr atSlot
  exact ⟨frame,family,question,traceSlot,child,(by dsimp [child]; omega),widthEq.symm,token,atSlot,
    source,parentSource,(fun e events body => context e events (widthEq ▸ body)),
    TStar.nil _,block,closed,openEvents,traceState,tracePending,coupled⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
