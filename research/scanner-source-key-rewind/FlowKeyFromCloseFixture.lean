import FlowKeyFromClose
import AlignedFlowOpeningFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.PreprocessIndentStable
open OwnerSource StreamBridge
namespace FlowKeyFromCloseFixture
open FrozenRootQuestionFixture (start closed slot opening gram colon eof value valueBody traceValueBody)
lemma sourceOwner : ∃ ending events, ScannerSurfCorr closed ending ∧
    (∀ e, SSLComments ending e → SBlockIndented 0 .blockOut slot e) ∧
    (∀ e, SSLComments ending e → TBlockIndented 0 .blockOut slot e events) ∧
    Owner start ending closed 0 ∧ goOut closed.tokens.toList [] = (events,[]) := by
  obtain ⟨q,_,level,_,column,lit,_,_,source,_⟩ := RightOpeningMetadataFixture.frozenClosed
  have qCol : q.col = 0 := by have h := glit_col lit; change 1 = q.col+1 at h; omega
  have widths : width closed level = 0 := column.symm.trans qCol
  obtain ⟨ending,events,corr,key,traceKey,owner,coupling⟩ := source.owner_from_flow
    (.nil _) lit AlignedFlowOpeningFixture.sourceClosed.2
    (by simpa only [widths] using TracePrefixFixture.separated 1 opening.chars 1)
    (by simpa only [widths] using AlignedFlowOpeningFixture.currentFloor)
  exact ⟨ending,events,corr,(by simpa only [widths] using key),(by simpa only [widths] using traceKey),
    (by simpa only [widths] using owner),(by simpa only [List.nil_append] using coupling)⟩

/-- The S key used below is produced from the actual flow close via the
    annotation projection. No old flow-key syntax/completed proof is used. -/
lemma ownerPays : SLYamlStream start eof := by
  obtain ⟨ending,_,corr,_,_,owner,_⟩ := sourceOwner
  have same : ending = gram :=
    (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans AlignedFlowFixture.actualCursor
  subst ending
  obtain ⟨q,oldSlot,token,key,complete,_⟩ := owner
  exact complete eof (.explicit _ _ _ _ _ _ _ token
    (key colon (TracePrefixFixture.comments _ _)) (.zero _) (.mk _ _) valueBody) eof (.nil _ _)

lemma tracePays : ∃ events, TLYamlStream start eof events ∧ goOut closed.tokens.toList [] = (events,[]) := by
  obtain ⟨ending,events,corr,_,key,_,coupling⟩ := sourceOwner
  have same : ending = gram :=
    (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans AlignedFlowFixture.actualCursor
  subst ending
  obtain ⟨q,_,level,_,column,token,_,_,_,_,trace,_⟩ := RightOpeningMetadataFixture.frozenClosed
  have qCol : q.col = 0 := by have h := glit_col token; change 1 = q.col+1 at h; omega
  have widths : width closed level = 0 := column.symm.trans qCol
  refine ⟨events,trace eof events ?_,coupling⟩
  rw [widths]
  simpa only [List.append_nil] using TCompactMap.mk _ _ _ _ _ _
    (TBlockMapEntry.explicit _ _ _ _ _ _ _ _ _ token
      (key colon (TracePrefixFixture.comments _ _)) (.zero _) (.mk _ _) traceValueBody)
    (TCompactMapTail.nil _ _)

#print axioms sourceOwner
#print axioms ownerPays
#print axioms tracePays
end FlowKeyFromCloseFixture
