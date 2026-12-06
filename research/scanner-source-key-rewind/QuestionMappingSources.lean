module
public import MappingSources
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum

lemma row_le_top {sc : ScannerState} (mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase sc) (level : Fin sc.indents.size) :
    sc.indents[level].column ≤ sc.currentIndent := by
  have lastLt : sc.indents.size-1 < sc.indents.size := by have := base.size_pos; omega
  have lower := L4YAML.Proofs.IndentStackMono.MonoArr.le_last mono
    (sc.indents.size-1) lastLt level.val level.isLt (by omega)
  change sc.indents[level].column ≤ (sc.indents[sc.indents.size-1]'lastLt).column at lower
  rw [← L4YAML.Proofs.IndentStackMono.currentIndent_eq_last base.size_pos] at lower
  exact lower

/-- Preserve each old mapping source while an actual question may append
    a new row. This lemma supplies no source for that new row. -/
lemma MappingSources.scanKey_old {start : SurfPos} {before after : ScannerState}
    (sources : MappingSources start before) (block : before.inFlow = false)
    (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (top : before.currentIndent ≤ (before.col : Int))
    (level : Fin after.indents.size) (oldBound : level.val < before.indents.size)
    (nonnegative : 0 ≤ after.indents[level].column)
    (mapping : after.indents[level].isSequence = false) :
    ∃ first, MapSource start first after level := by
  let old : Fin before.indents.size := ⟨level.val,oldBound⟩
  have actual := scanKey_existing_row block step old.val old.isLt
  have row : after.indents[level] = before.indents[old] := by
    change after.indents[level.val]? = some before.indents[old] at actual
    rw [Array.getElem?_eq_getElem level.isLt] at actual
    exact Option.some.inj actual
  obtain ⟨first,source⟩ := sources old (row ▸ nonnegative) (row ▸ mapping)
  have lower := row_le_top mono base old
  have positive : 0 ≤ before.indents[old].column := row ▸ nonnegative
  have bound : width before old ≤ before.col := by unfold width; omega
  exact ⟨first,source.scanKey block step slots base top rfl bound⟩

lemma scanKey_push_size {before after : ScannerState}
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (push : before.currentIndent < (before.col : Int)) :
    after.indents.size = before.indents.size+1 := by
  rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents block step]
  unfold pushMappingIndent
  simp [push,ScannerState.emit]

/-- A real pushed question constructs its new whole-map context and own
    question slot from the original active parent/sequence source. Existing
    contexts are all preserved. The opening is typed source syntax at the
    actual pre-dispatch cursor; no desired new map/owner frame is assumed.
    Universal supply of that active source/opening is a separate B phase. -/
lemma question_push_sources {start p question : SurfPos} {before after : ScannerState}
    {oldParent : Fin before.indents.size} {parent child : Fin after.indents.size}
    (sources : MappingSources start before)
    (original : ParentSlot start p before oldParent ∨ SeqSlot start p before oldParent)
    (corr : ScannerSurfCorr before question) (peek : before.peek? = some '?')
    (block : before.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators before '?' = .ok (some after))
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (push : before.currentIndent < (before.col : Int))
    (sameParent : parent.val = oldParent.val) (newChild : child.val = before.indents.size)
    (adjacent : child.val = parent.val+1)
    (opening : MapOpening after parent child p question) :
    MappingSources start after ∧
      ∃ slot, GLit '?' question slot ∧ ScannerSurfCorr after slot ∧
        MapSource start question after child ∧ ParentSlot start slot after child := by
  have step := dispatchBlock_question_scanKey dispatch
  have afterMono := L4YAML.Proofs.IndentStackMono.scanKey_mono block step mono base
  have lower := row_le_top mono base oldParent
  have positive : 0 ≤ before.indents[oldParent].column := original.elim (·.nonnegative) (·.nonnegative)
  have proper : width before oldParent < before.col := by unfold width; omega
  have source : MapSource start question after child := by
    rcases original with parentSource | sequenceSource
    · exact .of_parent (parentSource.scanKey block step slots base (Int.le_of_lt push) sameParent proper)
        opening afterMono adjacent
    · exact .of_sequence (sequenceSource.scanKey block step slots base (Int.le_of_lt push) sameParent proper)
        opening afterMono adjacent
  have size := scanKey_push_size block step push
  have kind : after.indents[child].isSequence = false := by
    have indents := L4YAML.Proofs.PreprocessIndentStable.scanKey_indents block step
    have found : after.indents[child.val]? = some {column := (before.col : Int),isSequence := false} := by
      rw [newChild,indents]
      unfold pushMappingIndent
      simp [push,ScannerState.emit]
    rw [Array.getElem?_eq_getElem child.isLt] at found
    exact congrArg IndentEntry.isSequence (Option.some.inj found)
  have family : MappingSources start after := by
    intro level nonnegative mapping
    by_cases old : level.val < before.indents.size
    · exact sources.scanKey_old block step slots base mono (Int.le_of_lt push) level old nonnegative mapping
    · have equal : level = child := Fin.ext (by have bound := level.isLt; omega)
      subst level
      exact ⟨question,source⟩
  obtain ⟨slot,token,afterCorr⟩ := dispatchBlockKey_full_prod _ question corr peek dispatch
  exact ⟨family,slot,token,afterCorr,source,source.question kind (.nil _) token⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
