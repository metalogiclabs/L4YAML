import RightOpeningMetadata
import FrozenRootQuestionFixture
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.StreamAccum OwnerSource
namespace RightOpeningMetadataFixture
open FrozenRootQuestionFixture (start input slot question opened middle closed gram colon eof value right opening inside
  bGram produced atSlot openedStep openFlow middleStep middleFlow closeStep)
lemma walkFound : (scanNextToken_preprocess question).toOption.join.isSome := by native_decide
def walkPair := (scanNextToken_preprocess question).toOption.join.get walkFound
def prepared := walkPair.1
def character := walkPair.2
lemma walk : scanNextToken_preprocess question = .ok (some (prepared,character)) :=
  TracePrefixRuntimeFixture.result_get_eq _ _
lemma beforeDepth : question.flowLevel = 0 := by native_decide
lemma afterDepth : 1 ≤ opened.flowLevel := by native_decide
lemma rightLanding : question.currentIndent < (prepared.col : Int) := by native_decide
lemma frozenClosed : ∃ q, FrozenRootQuestion start q slot closed := by
  obtain ⟨q,oldSlot,corr,frozen⟩ := root_question_freeze_of_open produced openedStep beforeDepth afterDepth walk rightLanding
  have same : oldSlot = slot := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans atSlot
  subst oldSlot
  exact ⟨q,(frozen.flow_step openFlow middleStep).flow_step middleFlow closeStep⟩
lemma plain : SNsPlain 1 .flowIn inside right :=
  .mk _ _ _ _ _ (.mk _ _ _ _ (.nonIndicator _ _ _ _
    (by unfold isNsPlainSafe isNsChar; decide) (by decide)) (.nil _)) (.nil _)
lemma sequence : SFlowSequence 1 .flowOut opening gram :=
  .nonempty _ _ _ _ _ _ _ (.mk _ _) (.none _)
    (.single _ _ _ _ _ (.node _ _ _ _ (.content _ _ _ _ (.plain _ _ _ _ plain))) (.none _)) (.mk _ _)
lemma traceSequence : TFlowSequence 1 .flowOut opening gram [] :=
  .nonempty _ _ _ _ _ _ _ _ (.mk _ _) (.none _)
    (.single _ _ _ _ _ _ (.node _ _ _ _ _ (.content _ _ _ _ _ (.plain _ _ _ _ plain))) (.none _)) (.mk _ _)
lemma keyBody (e : SurfPos) (comments : SSLComments gram e) : SBlockIndented 0 .blockOut slot e :=
  .node _ _ _ _ (.flowInBlock _ _ _ _ _ _ (TracePrefixFixture.separated 1 _ _)
    (.content _ _ _ _ (.flowSeq _ _ _ _ sequence)) comments)
lemma traceKeyBody (e : SurfPos) (comments : SSLComments gram e) : TBlockIndented 0 .blockOut slot e [] :=
  .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ (TracePrefixFixture.separated 1 _ _)
    (.content _ _ _ _ _ (.flowSeq _ _ _ _ _ traceSequence)) comments)
lemma valueBody : SBlockIndented 0 .blockOut value eof :=
  OwnerMapPrefixFixture.plainBlock 0 'b' _ _ (by unfold isNsPlainSafe isNsChar; decide)
    (by decide) _ (TracePrefixFixture.comments _ _)
lemma traceValueBody : TBlockIndented 0 .blockOut value eof [] :=
  .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ (TracePrefixFixture.separated 1 _ _)
    (.content _ _ _ _ _ (TracePrefixFixture.plainAt 1 'b' _ _
      (by unfold isNsPlainSafe isNsChar; decide) (by decide))) (TracePrefixFixture.comments _ _))

lemma retainedSlotPays : SLYamlStream start eof := by
  obtain ⟨q,_,level,_,column,lit,kind,marked,_,parent,_⟩ := frozenClosed
  have qCol : q.col = 0 := by have h := glit_col lit; change 1 = q.col+1 at h; omega
  have widths : width closed level = 0 := column.symm.trans qCol
  have fill : Fill closed level slot colon := by
    simpa only [Fill,kind,Bool.false_eq_true,↓reduceIte,widths] using keyBody colon (TracePrefixFixture.comments _ _)
  have payment := parent.resume colon fill (width closed level) marked (Nat.le_refl _)
  rw [widths] at payment
  exact (payment _ _ (.zero _) (.mk _ _) _ valueBody).close

lemma retainedOwnerPays : SLYamlStream start eof := by
  obtain ⟨q,frozen⟩ := frozenClosed
  obtain ⟨level,lit,column,ownerFromKey⟩ := frozen.key_owner
  have qCol : q.col = 0 := by have h := glit_col lit; change 1 = q.col+1 at h; omega
  have widths : width closed level = 0 := column.symm.trans qCol
  obtain ⟨oldQ,oldSlot,oldToken,key,complete,_⟩ := ownerFromKey gram
    (by intro e comments; simpa only [widths] using keyBody e comments)
  exact complete eof (.explicit _ _ _ _ _ _ _ oldToken
    (key colon (TracePrefixFixture.comments _ _)) (by simpa only [widths] using SIndent.zero colon)
    (.mk _ _) (by simpa only [widths] using valueBody)) eof (.nil _ _)

lemma retainedTracePays : TLYamlStream start eof [] := by
  obtain ⟨q,_,level,_,column,lit,_,_,_,_,trace,_⟩ := frozenClosed
  have qCol : q.col = 0 := by have h := glit_col lit; change 1 = q.col+1 at h; omega
  have widths : width closed level = 0 := column.symm.trans qCol
  apply trace eof []
  rw [widths]
  exact .mk _ _ _ _ _ _ (.explicit _ _ _ _ _ _ _ _ _ lit
    (traceKeyBody colon (TracePrefixFixture.comments _ _)) (.zero _) (.mk _ _) traceValueBody) (.nil _ _)

#print axioms frozenClosed
#print axioms retainedSlotPays
#print axioms retainedOwnerPays
#print axioms retainedTracePays
end RightOpeningMetadataFixture
