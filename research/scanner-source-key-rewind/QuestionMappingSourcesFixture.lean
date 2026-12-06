import QuestionMappingSources
import SequenceTraceRuntimeFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open OwnerSource BareSequenceQuestionFixture
namespace QuestionMappingSourcesFixture
abbrev before := SequenceTraceRuntimeFixture.prepared
abbrev after := SequenceTraceRuntimeFixture.after
lemma size : before.indents.size = 3 := by native_decide
def root : Fin before.indents.size := ⟨1,by rw [size]; decide⟩
def parent : Fin before.indents.size := ⟨2,by rw [size]; decide⟩
def zero : Fin before.indents.size := ⟨0,by rw [size]; decide⟩
lemma widths : width before root = 0 ∧ width before parent = 2 := by native_decide
lemma beforeMarks : L4YAML.Proofs.RegisterWitness.markedCols before = [0] := by native_decide
lemma zeroColumn : before.indents[zero].column = -1 := by native_decide
lemma mono : L4YAML.Proofs.IndentStackMono.Mono before :=
  L4YAML.Proofs.IndentStackMono.preprocess_mono SequenceTraceRuntimeFixture.prepEq
    (OwnerRowGeometryFixture.prefix_bundle SequenceTraceRuntimeFixture.beforeAt).mono
lemma rootParent : ParentSlot start first before root :=
  root_question (by native_decide) (by native_decide)
    (by intro c _ bound; rw [widths.1] at bound ⊢; omega)
    rfl (by simpa only [widths.1] using SIndent.zero start) (.mk _ _)
lemma firstOpening : MapOpening before root parent first key :=
  .landed (by rw [widths.1,widths.2]; decide) (comments _ _)
    (by simpa only [widths.2] using two key.chars)
lemma rootMap : MapSource start start before root :=
  .root (by native_decide) (by intro c _ below; rw [widths.1] at below; omega)
    rfl (.nil _) (by simpa only [widths.1] using SIndent.zero start)
lemma parentMap : MapSource start key before parent := .of_parent rootParent firstOpening mono rfl
lemma sequenceSource : SeqSlot start seqSlot before parent :=
  implicit_value_indentless rootParent firstOpening (.nil _) BareSequenceQuestionFixture.parsed
    (.mk _ _) (comments _ _) (by simpa only [widths.2] using two dash.chars) (.mk _ _) safe mono rfl
    (by rw [widths.2,beforeMarks]; decide)
lemma allBefore : MappingSources start before := by
  intro level nonnegative _
  by_cases atRoot : level.val = 1
  · have equal : level = root := Fin.ext atRoot
    subst level
    exact ⟨start,rootMap⟩
  by_cases atParent : level.val = 2
  · have equal : level = parent := Fin.ext atParent
    subst level
    exact ⟨key,parentMap⟩
  have bounded : level.val < 3 := Nat.lt_of_lt_of_le level.isLt (Nat.le_of_eq size)
  have atZero : level.val = 0 := by omega
  have equal : level = zero := Fin.ext atZero
  subst level
  rw [zeroColumn] at nonnegative
  omega
lemma pushResult : MappingSources start after ∧
    ∃ slot, GLit '?' q slot ∧ L4YAML.Proofs.CouplingBridge.ScannerSurfCorr after slot ∧
      MapSource start q after SequenceTraceRuntimeFixture.childLevel ∧
      ParentSlot start slot after SequenceTraceRuntimeFixture.childLevel := by
  have bundle := OwnerRowGeometryFixture.prefix_bundle SequenceTraceRuntimeFixture.beforeAt
  exact question_push_sources allBefore (.inr sequenceSource)
    SequenceTraceRuntimeFixture.corr SequenceTraceRuntimeFixture.peek SequenceTraceRuntimeFixture.noFlow
    SequenceTraceRuntimeFixture.dispatch
    (L4YAML.Proofs.PendingKeySound.preprocess_sound SequenceTraceRuntimeFixture.prepEq bundle.sound bundle.mono).slots
    (L4YAML.Proofs.IndentStackBase.preprocess_base SequenceTraceRuntimeFixture.prepEq bundle.base)
    mono (by native_decide) rfl (by native_decide) rfl SequenceTraceRuntimeFixture.opening
lemma combined : StreamBridge.TDepth0 start after ∧ MappingSources start after ∧
    ∃ slot, GLit '?' q slot ∧ L4YAML.Proofs.CouplingBridge.ScannerSurfCorr after slot ∧
      MapSource start q after SequenceTraceRuntimeFixture.childLevel ∧
      ParentSlot start slot after SequenceTraceRuntimeFixture.childLevel := by
  obtain ⟨slot,_,corr,state,pending⟩ := SequenceTraceRuntimeFixture.producer
  exact ⟨⟨false,start,slot,[],[],[],state,pending,corr,nofun⟩,pushResult⟩
lemma actualPush : after.indents.size = before.indents.size+1 ∧
    before.indents[parent].isSequence = false ∧
    L4YAML.Proofs.RegisterWitness.markedCols after = [0,4] := by native_decide
#print axioms pushResult
#print axioms combined
end QuestionMappingSourcesFixture
