import ActualQuestionPush
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- A same-column later question ends the previous empty explicit key.
    The real walk supplies its comments and indentation. Both entry
    histories are produced, with the SAME origin, endpoint and empty events. -/
lemma actual_same_question_history {before prep after : ScannerState}
    {first slot question : SurfPos}
    (token : GLit '?' first slot) (corr : ScannerSurfCorr before slot)
    (next : NextIsSep before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'?')))
    (prepared : ScannerSurfCorr prep question) (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (same : question.col = first.col) :
    GStar (GSeq (SBlockMapEntry first.col) (SIndent first.col)) first question ∧
      TMapPrefix first.col first question [] := by
  have literal : slot.col = first.col+1 := by cases token; rfl
  have landed : ∃ line, SSLComments slot line ∧ line.col = 0 ∧ SIndent question.col line question := by
    rcases actual_question_layout corr next walk prepared block dispatch with compact | landed
    · obtain ⟨offset,indent⟩ := compact
      have columns := L4YAML.Proofs.LandingTab.SIndent_col' indent
      omega
    · exact landed
  obtain ⟨line,comments,_,indent⟩ := landed
  have oldIndent : SIndent first.col line question := same ▸ indent
  have surface : SBlockMapEntry first.col first line :=
    .explicitEmpty _ _ _ _ token (.empty _ _ _ _ comments)
  have trace : TBlockMapEntry first.col first line [] :=
    .explicitEmpty _ _ _ _ _ token (.empty _ _ _ _ comments)
  refine ⟨GStar.cons _ _ _ (GSeq.mk _ _ _ surface oldIndent) (.nil _),?_⟩
  simpa using TStar.cons _ _ _ _ _
    (TSeq.mk _ _ _ _ _ trace (show Lift (SIndent first.col) line question [] from ⟨oldIndent,rfl⟩))
    (TStar.nil question)

/-- Actual same-row completion advances BOTH original contexts. It does
    not guess a child map or erase the old entry. Runtime row reindexing
    and production of the next complete live phase remain separate work. -/
lemma MapSourcePair.actual_same_question {start first slot question : SurfPos}
    {prior : List SerializationWellFormed.Event} {before prep after : ScannerState}
    {level : Fin before.indents.size}
    (source : MapSourcePair start first prior before level)
    (widthFirst : width before level = first.col)
    (token : GLit '?' first slot) (corr : ScannerSurfCorr before slot)
    (next : NextIsSep before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'?')))
    (prepared : ScannerSurfCorr prep question) (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (same : question.col = first.col) : MapSourcePair start question prior before level := by
  obtain ⟨surface,trace⟩ := actual_same_question_history token corr next walk prepared block dispatch same
  have historyS : MapPrefix before level first question := by rw [MapPrefix,widthFirst]; exact surface
  have historyT : TMapPrefix (width before level) first question [] := widthFirst.symm ▸ trace
  simpa only [List.append_nil] using source.after_history historyS historyT

/-- The current phase supplies the original source and first position;
    caller supplies only the real same-column scanner transition. This
    exports the advanced context at the retained before row, not an
    after-phase or after-row claim. -/
lemma QuestionSourcePairs.actual_same_question_source {start question : SurfPos}
    {prior : List SerializationWellFormed.Event} {before prep after : ScannerState}
    (phase : QuestionSourcePairs start prior before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,'?')))
    (prepared : ScannerSurfCorr prep question) (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (same : question.col = before.currentIndent.toNat) :
    ∃ level : Fin before.indents.size, level.val = before.indents.size-1 ∧
      MapSourcePair start question prior before level := by
  obtain ⟨first,slot,level,top,column,token,corr,original,_⟩ := phase.parent
  have positive : 0 < before.indents.size := by have := level.isLt; omega
  have current := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last positive
  have widthCurrent : width before level = before.currentIndent.toNat := by
    have lastLt : before.indents.size-1 < before.indents.size := by omega
    have found := congrArg (fun i : Nat => before.indents[i]?) top
    rw [Array.getElem?_eq_getElem level.isLt,Array.getElem?_eq_getElem lastLt] at found
    have row := Option.some.inj found
    exact (congrArg (fun entry : IndentEntry => entry.column.toNat) row).trans
      (congrArg Int.toNat current.symm)
  have sameFirst : question.col = first.col := by omega
  exact ⟨level,top,original.actual_same_question column.symm token corr phase.next walk prepared block dispatch sameFirst⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
