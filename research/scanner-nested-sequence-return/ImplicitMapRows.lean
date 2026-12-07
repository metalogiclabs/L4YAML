import ActualProperBlockLeaf
import OriginalSequenceMapKey
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- A real implicit ':' pushes at its SAVED KEY column,not at the colon.
All row identity/size facts are produced from scanValue. The live-clear
condition is a computed BEFORE-state branch guard,not an after premise. -/
lemma scanValue_implicit_rows {before after : ScannerState}
    (block : before.inFlow = false)
    (live : (scanValueClearKey before).simpleKey.possible = true)
    (proper : before.currentIndent < (before.simpleKey.pos.col:Int))
    (step : scanValue before = .ok after) :
    after.indents = before.indents.push {column := (before.simpleKey.pos.col:Int),isSequence := false} := by
  have clear := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields before
  have key : (scanValueClearKey before).simpleKey = before.simpleKey := by
    rcases scanValueClearKey_simpleKey before with same | cleared
    · exact same
    · rw [cleared] at live
      cases live
  have current := currentIndent_of_indents_eq clear.2.1
  have prepared : (scanValuePrepare (scanValueClearKey before)).indents =
      before.indents.push {column := (before.simpleKey.pos.col:Int),isSequence := false} := by
    unfold scanValuePrepare
    rw [ite_eq_left live,clear.2.2.1,block]
    simp only [Bool.not_false,ite_true]
    rw [key,current,ite_eq_left proper]
    exact congrArg (fun rows => rows.push {column := (before.simpleKey.pos.col:Int),isSequence := false}) clear.2.1
  unfold scanValue at step
  simp only [bind,Except.bind] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  split at step <;> try contradiction
  simp only [Except.ok.injEq] at step
  subst step
  simpa only [ScannerState.emit,ScannerLoopInvariant.advance_indents] using prepared

/-- The SAME original paired sequence source and recursive provenance
survive actual implicit map construction. The root row and surviving-mark
restriction are produced;no after row/source/owner premise is accepted. -/
lemma implicit_colon_preserves_original {start slot : SurfPos} {prior : List Event}
    {before after : ScannerState} {root : Fin before.indents.size}
    (source : SeqSlotPair start slot prior before root)
    (retained : SeqTraceRetain start slot prior before root)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (block : before.inFlow = false)
    (live : (scanValueClearKey before).simpleKey.possible = true)
    (proper : before.currentIndent < (before.simpleKey.pos.col:Int))
    (step : scanValue before = .ok after) :
    ∃ returned : Fin after.indents.size, returned.val=root.val ∧
      SeqSlotPair start slot prior after returned ∧ SeqTraceRetain start slot prior after returned := by
  have rows := scanValue_implicit_rows block live proper step
  let returned : Fin after.indents.size := ⟨root.val,by rw [rows]; simp only [Array.size_push]; have := root.isLt; omega⟩
  have found : after.indents[root.val]? = some before.indents[root] :=
    (congrArg (fun array : Array IndentEntry => array[root.val]?) rows).trans (Array.getElem?_push_lt root.isLt)
  change after.indents[returned.val]? = some before.indents[root] at found
  rw [Array.getElem?_eq_getElem returned.isLt] at found
  have row : after.indents[returned] = before.indents[root] := Option.some.inj found
  have cover : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols after, c ∈ L4YAML.Proofs.RegisterWitness.markedCols before := by
    intro c member
    exact (L4YAML.Proofs.RegisterWitness.scanValue_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before) slots).mem member
  exact ⟨returned,rfl,source.reindex row (fun c member _ => cover c member),retained.reindex row (fun c member _ => cover c member)⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
