import MappingSources
import QuestionReplacementFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open OwnerSource QuestionReplacementFixture
namespace MappingSourcesFixture
lemma size : before.indents.size = 3 := by native_decide
def zero : Fin before.indents.size := ⟨0,by rw [size]; decide⟩
lemma zeroColumn : before.indents[zero].column = -1 := by native_decide
lemma rootMap : MapSource start start before originalRoot :=
  .root (by native_decide)
    (by intro c _ below; rw [oldWidths.1] at below; omega)
    rfl (.nil _) (by simpa only [oldWidths.1] using SIndent.zero start)
lemma childMap : MapSource start firstQuestion before originalLevel := by
  have parent : ParentSlot start rootSlot before originalRoot :=
    root_question (by native_decide) (by native_decide)
      (by intro c _ bound; rw [oldWidths.1] at bound ⊢; omega)
      rfl (by simpa only [oldWidths.1] using SIndent.zero start) (.mk _ _)
  have opening : MapOpening before originalRoot originalLevel rootSlot firstQuestion :=
    .landed (by rw [oldWidths.1,oldWidths.2]; decide) (comments _ _)
      (by simpa only [oldWidths.2] using two firstQuestion.chars)
  exact .of_parent parent opening (OwnerRowGeometryFixture.prefix_bundle beforeAt).mono rfl
lemma allBefore : MappingSources start before := by
  intro level nonnegative _
  by_cases atRoot : level.val = 1
  · have equal : level = originalRoot := Fin.ext atRoot
    subst level
    exact ⟨start,rootMap⟩
  by_cases atChild : level.val = 2
  · have equal : level = originalLevel := Fin.ext atChild
    subst level
    exact ⟨firstQuestion,childMap⟩
  have bounded : level.val < 3 := Nat.lt_of_lt_of_le level.isLt (Nat.le_of_eq size)
  have atZero : level.val = 0 := by omega
  have equal : level = zero := Fin.ext atZero
  subst level
  rw [zeroColumn] at nonnegative
  omega
lemma allPrepared : MappingSources start prepared := allBefore.preprocess prepEq
lemma allAfter : MappingSources start after := by
  have bundle := OwnerRowGeometryFixture.prefix_bundle beforeAt
  exact allPrepared.scanKey_noPush (by native_decide)
    (L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey dispatch)
    (L4YAML.Proofs.PendingKeySound.preprocess_sound prepEq bundle.sound bundle.mono).slots
    (L4YAML.Proofs.IndentStackBase.preprocess_base prepEq bundle.base)
    (L4YAML.Proofs.IndentStackMono.preprocess_mono prepEq bundle.mono) (by native_decide)
lemma nonemptyAfter : L4YAML.Proofs.RegisterWitness.markedCols after = [0,2] := marks.2
lemma cReached : (prefixAt input 7).isSome := by native_decide
def atC := (prefixAt input 7).get cReached
lemma sameRowsC : atC.indents = after.indents := by native_decide
lemma cMarks : L4YAML.Proofs.RegisterWitness.markedCols atC = [0] := by native_decide
lemma allAtC : MappingSources start atC := by
  apply allAfter.transport sameRowsC
  intro column member
  rw [cMarks] at member
  simp only [List.mem_singleton] at member
  subst column
  rw [nonemptyAfter]
  decide
lemma unwindFound : (scanNextToken_preprocess atC).toOption.join.isSome := by native_decide
def unwindPair := (scanNextToken_preprocess atC).toOption.join.get unwindFound
def unwound := unwindPair.1
lemma unwindChar : unwindPair.2 = ':' := by native_decide
lemma unwindEq : scanNextToken_preprocess atC = .ok (some (unwound,':')) := by
  have actual := TracePrefixRuntimeFixture.result_get_eq (scanNextToken_preprocess atC) unwindFound
  change scanNextToken_preprocess atC = .ok (some (unwound,unwindPair.2)) at actual
  rw [unwindChar] at actual
  exact actual
lemma allUnwound : MappingSources start unwound := allAtC.preprocess unwindEq
lemma actualPop : atC.indents.size = 3 ∧ unwound.indents.size = 2 ∧
    L4YAML.Proofs.RegisterWitness.markedCols unwound = [0] := by native_decide
#print axioms allBefore
#print axioms allPrepared
#print axioms allAfter
#print axioms allUnwound
end MappingSourcesFixture
