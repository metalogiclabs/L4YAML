import MappingSourcePairs
import NoPendingRootSources
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The actual first question creates exactly its map row above the
    sentinel. This is derived from the real seed/walk/dispatcher. -/
lemma seed_question_indents (input : String) {prep after : ScannerState}
    (walk : scanNextToken_preprocess (scanSeed input) = .ok (some (prep,'?')))
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after)) :
    after.indents = #[{column := -1,isSequence := false},{column := (prep.col : Int),isSequence := false}] := by
  have seedRows : (scanSeed input).indents = #[{column := -1,isSequence := false}] := by
    unfold scanSeed
    split
    · rw [L4YAML.Proofs.DirectiveRuns.consumeBOM_indents]; rfl
    · rfl
  have prepared : prep.indents = #[{column := -1,isSequence := false}] :=
    (preprocess_root_indents walk (by rw [seedRows]; decide)).trans seedRows
  let active := if prep.allowDirectives then
    {prep with allowDirectives := false,documentEverStarted := true} else prep
  have activeRows : active.indents = #[{column := -1,isSequence := false}] := by
    dsimp [active]; split <;> exact prepared
  have activeCol : active.col = prep.col := by dsimp [active]; split <;> rfl
  have prepZero : prep.flowLevel = 0 :=
    (preprocess_preserves_flowLevel (scanSeed input) prep '?' walk).trans (scanSeed_depth0 input).1
  have activeBlock : active.inFlow = false := by
    dsimp [active]
    split <;> (unfold ScannerState.inFlow; rw [prepZero]; rfl)
  have current : active.currentIndent = -1 := by simp [ScannerState.currentIndent,activeRows]
  have pushPrep : active.currentIndent < (prep.col : Int) := by omega
  have scanned : scanKey active = .ok after := dispatchBlock_question_scanKey dispatch
  rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents activeBlock scanned]
  unfold pushMappingIndent
  simp [pushPrep,ScannerState.emit,activeRows,activeCol]

/-- Universal production from the REAL first question. No S/T map
    source, history, output family, row count or desired trace is supplied.
    The existing joint root producer and actual stack shape cover every row. -/
lemma seed_question_produces_pairs (input : String) {prep after : ScannerState}
    (walk : scanNextToken_preprocess (scanSeed input) = .ok (some (prep,'?')))
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      '?' = .ok (some after)) :
    RootQuestionProduced ⟨input.toList,0⟩ after ∧ MappingSourcePairs ⟨input.toList,0⟩ after := by
  have produced := seed_question_sources input walk dispatch
  refine ⟨produced,?_⟩
  obtain ⟨_,_,question,slot,child,childTop,_,_,_,surface,_,trace,_⟩ := produced
  have rows := seed_question_indents input walk dispatch
  intro level nonnegative mapping
  have size : after.indents.size = 2 := by rw [rows]; rfl
  have childIndex : child.val = 1 := by omega
  have levelIndex : level.val = 1 := by
    have bound : level.val < 2 := by omega
    by_cases index : level.val = 0
    · have column : after.indents[level].column = -1 := by simp [rows,index]
      omega
    · omega
  have same : level = child := Fin.ext (levelIndex.trans childIndex.symm)
  subst level
  exact ⟨question,[],surface,fun e ev body => by simpa only [List.nil_append] using trace e ev body⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
