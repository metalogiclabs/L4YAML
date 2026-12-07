import TraceOriginalOwners
import PairedQuestionSources
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.RegisterWitness L4YAML.Proofs.CouplingBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The actual first question's marks belong to its sole nonnegative row.
    The sentinel cannot become an ancestor owner. -/
lemma seed_question_original_domain (input : String) {prep after : ScannerState}
    (walk : scanNextToken_preprocess (scanSeed input) = .ok (some (prep,'?')))
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (step : scanNextToken (scanSeed input) = .ok (some after)) :
    ∀ column ∈ markedCols after, column = prep.col := by
  have rows := seed_question_indents input walk dispatch
  have bundle := (scanSeed_depth0 input).2.2.2.step step
  intro column marked
  obtain ⟨i,line,c,pending,atColumn,equals⟩ := markedCols_mem.mp marked
  obtain ⟨actual,same,nonnegative⟩ := bundle.sound.slots.2 i line pending
  have columnEq : actual = c := Option.some.inj (same.symm.trans atColumn)
  subst actual
  rw [L4YAML.Proofs.PendingKeySound.indentColumns_getElem?] at atColumn
  have inBounds : i < after.indents.size := by
    cases h : after.indents[i]? with
    | none => simp [h] at atColumn
    | some row => exact (Array.getElem?_eq_some_iff.mp h).1
  have size : after.indents.size = 2 := by rw [rows]; rfl
  by_cases zero : i = 0
  · subst i
    simp [rows] at atColumn
    omega
  · have one : i = 1 := by omega
    subst i
    simp [rows] at atColumn
    omega

/-- The seed produces the original trace-return parent, rather than
    assuming it at a later ancestor colon. No semantic source/owner input. -/
lemma seed_question_original_trace_parent (input : String) {prep after : ScannerState}
    (walk : scanNextToken_preprocess (scanSeed input) = .ok (some (prep,'?')))
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after))
    (step : scanNextToken (scanSeed input) = .ok (some after)) :
    QuestionSourcePairs ⟨input.toList,0⟩ [] after ∧
    ∃ (question slot : SurfPos) (level : Fin after.indents.size),
      level.val = after.indents.size-1 ∧ question.col = width after level ∧ GLit '?' question slot ∧ ScannerSurfCorr after slot ∧
      MapSourcePair ⟨input.toList,0⟩ question [] after level ∧
      MapTraceRetain ⟨input.toList,0⟩ question [] after level ∧
      ParentSlotPair ⟨input.toList,0⟩ slot [] after level ∧
      ParentTraceRetain ⟨input.toList,0⟩ slot [] after level := by
  have phase := seed_question_phase input walk dispatch
  obtain ⟨question,slot,level,top,column,token,corr,source,parent⟩ := phase.parent
  have rows := seed_question_indents input walk dispatch
  have size : after.indents.size = 2 := by rw [rows]; rfl
  have index : level.val = 1 := by omega
  have widthEq : width after level = prep.col := by simp [width,rows,index]
  have domain := seed_question_original_domain input walk dispatch step
  have retained : MapTraceRetain ⟨input.toList,0⟩ question [] after level :=
    .root (by intro c mark below; have same := domain c mark; omega)
  have mapping := question_frame_kind phase.produced.1 top
  exact ⟨phase,question,slot,level,top,column,token,corr,source,retained,parent,MapTraceRetain.question source retained mapping token⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
