import ActualSequenceLeafAt
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The completed INNER item with both original roles and their linked
S/T grammar context. Every selected level is an actual current row. -/
structure NestedSequenceCompletedOrigins (start : SurfPos) (prior : List Event) (sc : ScannerState)
    (parent : Fin sc.indents.size) (parentSlot : SurfPos) : Prop where
  phase : CompletedSequenceProduced start prior sc
  origin : ∃ (child : Fin sc.indents.size) (slot gram scan : SurfPos),
    child.val = sc.indents.size-1 ∧ parent.val < child.val ∧
    SeqSlotPair start parentSlot prior sc parent ∧ SeqTraceRetain start parentSlot prior sc parent ∧
    SequenceItemContext sc parent child parentSlot slot [] ∧
    SeqSlotPair start slot prior sc child ∧ SeqTraceRetain start slot prior sc child ∧
    ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
    (∀ mid, SSLComments gram mid → SBlockIndented (width sc child) .blockIn slot mid) ∧
    (∀ mid, SSLComments gram mid → TBlockIndented (width sc child) .blockIn slot mid [])

lemma NestedSequenceCompletedOrigins.inner {start : SurfPos} {prior : List Event} {sc : ScannerState}
    {parent : Fin sc.indents.size} {parentSlot : SurfPos}
    (current : NestedSequenceCompletedOrigins start prior sc parent parentSlot) : CompletedTraceOrigins start prior sc := by
  obtain ⟨child,slot,gram,scan,top,_,_,_,_,source,retained,corr,white,itemS,itemT⟩ := current.origin
  exact ⟨current.phase,slot,child,gram,scan,top,source,retained,corr,white,itemS,itemT⟩

lemma NestedSequenceOrigins.actual_leaf {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState} {ch : Char}
    {parent : Fin before.indents.size} {parentSlot : SurfPos}
    (current : NestedSequenceOrigins start prior before parent parentSlot) (bundle : ScanBundle before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (block : prep.inFlow = false)
    (notDoc : (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep).col = 0 →
      atDocumentBoundary (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (step : scanNextToken_dispatchContent
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep) ch = .ok after)
    (proper : before.currentIndent < (prep.col : Int)) : ∃ returned : Fin after.indents.size, returned.val = parent.val ∧
      NestedSequenceCompletedOrigins start prior after returned parentSlot := by
  obtain ⟨child,slot,top,lower,corr,original,retained,context⟩ := current.enclosing
  obtain ⟨actual,gram,scan,index,topAfter,childSource,childRetained,atScan,whites,itemT,itemS,_⟩ :=
    current.phase.actual_leaf_at bundle corr top walk block notDoc amp alias tag literal folded step proper
  have arrays := preprocess_indents_at_or_right walk (Int.le_of_lt proper)
  let atPrep : Fin prep.indents.size := ⟨parent.val,by rw [arrays]; exact parent.isLt⟩
  have prepRow : prep.indents[atPrep] = before.indents[parent] := by simp only [arrays]; rfl
  let active := if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = prep.indents := by dsimp [active]; split <;> rfl
  have activeMarks : active.pendingKeys = prep.pendingKeys := by dsimp [active]; split <;> rfl
  let atActive : Fin active.indents.size := ⟨parent.val,by rw [activeRows,arrays]; exact parent.isLt⟩
  have activeRow : active.indents[atActive] = prep.indents[atPrep] := by simp only [activeRows]; rfl
  have originalActive := (original.preprocess walk prepRow).reindex activeRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using member)
  have retainedActive := (retained.preprocess walk prepRow).reindex activeRow (by
    intro c member _
    simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,activeRows,activeMarks] using member)
  have afterRows := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents step
  have rows : after.indents = before.indents := afterRows.trans (activeRows.trans arrays)
  let actualParent : Fin after.indents.size := ⟨parent.val,by rw [rows]; exact parent.isLt⟩
  have parentRow : after.indents[actualParent] = before.indents[parent] := by simp only [rows]; rfl
  have childRow : after.indents[actual] = before.indents[child] := by
    have found : after.indents[actual.val]? = some before.indents[child] := by rw [index,rows]; exact Array.getElem?_eq_getElem child.isLt
    rw [Array.getElem?_eq_getElem actual.isLt] at found
    exact Option.some.inj found
  have originalAfter : SeqSlotPair start parentSlot prior after actualParent := originalActive.content step rfl
  have retainedAfter : SeqTraceRetain start parentSlot prior after actualParent := retainedActive.content step rfl
  have contextAfter := context.reindex parentRow childRow
  have completed := current.phase.phase.actual_leaf_live bundle walk block notDoc amp alias tag literal folded step proper
  exact ⟨actualParent,rfl,completed,actual,slot,gram,scan,topAfter,by change parent.val < actual.val; omega,
    originalAfter,retainedAfter,contextAfter,childSource,childRetained,atScan,whites,itemS,itemT⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
