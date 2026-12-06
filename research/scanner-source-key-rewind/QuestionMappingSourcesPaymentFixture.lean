import QuestionMappingSourcesFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.StreamAccum
open OwnerSource BareSequenceQuestionFixture
namespace QuestionMappingSourcesPaymentFixture

/-- Spend the newly manufactured question source, rather than assuming an
    owner at the later value. Its original key certificate is retained
    through own-mark consumption; ancestor0 remains in the actual domain. -/
lemma originalOwnerAfterValue : Owner start hGram afterI 4 := by
  obtain ⟨slot,token,_,_,source⟩ := QuestionMappingSourcesFixture.pushResult.2
  have sameSlot : slot = qSlot := by cases token; rfl
  subst slot
  apply source.retain hGram afterI
  · intro column member _
    rw [iMarks] at member
    simp only [List.mem_singleton] at member
    subst column
    rw [SequenceTraceRuntimeFixture.marks]
    decide
  · intro e ws
    have kind : SequenceTraceRuntimeFixture.after.indents[SequenceTraceRuntimeFixture.childLevel].isSequence = false := by
      native_decide
    simpa only [Fill,kind,Bool.false_eq_true,↓reduceIte,SequenceTraceRuntimeFixture.widths.2] using hComplete e ws
  · rw [SequenceTraceRuntimeFixture.marks]
    decide
  · rw [SequenceTraceRuntimeFixture.widths.2]
    exact Nat.le_refl _

lemma ancestorPaid : ExplValueLine start 0 rootColon :=
  originalOwnerAfterValue.colonAncestorReturn (comments _ _) (four childColon.chars) (.mk _ _)
    0 (by rw [iMarks]; decide) (by decide) rootColon
    (iComplete _ (comments _ _)) rootColon (.nil _ _)

lemma grammar : SLYamlStream start eof :=
  (ancestorPaid _ _ (.zero _) (.mk _ _) eof bBlock).close

#print axioms originalOwnerAfterValue
#print axioms ancestorPaid
#print axioms grammar
end QuestionMappingSourcesPaymentFixture
