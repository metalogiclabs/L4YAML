import SequenceTracePrefix
import QuestionAncestorTransport
import BareSequenceQuestionFixture
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
open OwnerSource BareSequenceQuestionFixture
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace SequenceTraceRuntimeFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)

lemma prefix_corr {source : String} {n : Nat} {sc : ScannerState}
    (reached : prefixAt source n = some sc) : ∃ p, ScannerSurfCorr sc p := by
  induction n generalizing sc with
  | zero =>
    simp only [prefixAt,Option.some.injEq] at reached
    subst sc
    obtain ⟨_,_,p,_,_,_,_,_,corr,_⟩ := (StreamBridge.scanSeed_depth0 source).2.1
    exact ⟨p,corr⟩
  | succ n ih =>
    obtain ⟨old,atOld,step⟩ := OwnerRowGeometryFixture.prefix_succ reached
    obtain ⟨p,corr⟩ := ih atOld
    exact scanNextToken_corr old p corr sc step

lemma prefix_receipt {source : String} {tokens : Array (Positioned YamlToken)}
    (accepted : scan source = .ok tokens) {n : Nat} {sc : ScannerState}
    (reached : prefixAt source n = some sc) : RunReceipt tokens sc := by
  induction n generalizing sc with
  | zero =>
    simp only [prefixAt,Option.some.injEq] at reached
    exact reached ▸ RunReceipt.seed accepted
  | succ n ih =>
    obtain ⟨old,atOld,step⟩ := OwnerRowGeometryFixture.prefix_succ reached
    exact (ih atOld).step step

lemma reached : (prefixAt input 4).isSome := by native_decide
def before := (prefixAt input 4).get reached
lemma beforeAt : prefixAt input 4 = some before := TracePrefixRuntimeFixture.option_get_eq _ _
lemma prepFound : (scanNextToken_preprocess before).toOption.join.isSome := by native_decide
def prepPair := (scanNextToken_preprocess before).toOption.join.get prepFound
def prepared := prepPair.1
lemma prepChar : prepPair.2 = '?' := by native_decide
lemma prepEq : scanNextToken_preprocess before = .ok (some (prepared,'?')) := by
  have actual := TracePrefixRuntimeFixture.result_get_eq (scanNextToken_preprocess before) prepFound
  change scanNextToken_preprocess before = .ok (some (prepared,prepPair.2)) at actual
  rw [prepChar] at actual
  exact actual
lemma preparedCursor : TracePrefixRuntimeFixture.cursor prepared = q := by native_decide
lemma corr : ScannerSurfCorr prepared q := by
  obtain ⟨p,corr⟩ := prefix_corr beforeAt
  obtain ⟨r,atQ⟩ := scanNextToken_preprocess_corr before p corr prepared '?' prepEq
  exact ((TracePrefixRuntimeFixture.cursor_eq atQ).symm.trans preparedCursor) ▸ atQ
lemma peek : prepared.peek? = some '?' := by native_decide
lemma noFlow : prepared.inFlow = false := by native_decide
lemma found : (scanNextToken_dispatchBlockIndicators prepared '?').toOption.join.isSome := by native_decide
def after := (scanNextToken_dispatchBlockIndicators prepared '?').toOption.join.get found
lemma dispatch : scanNextToken_dispatchBlockIndicators prepared '?' = .ok (some after) :=
  TracePrefixRuntimeFixture.result_get_eq _ _
lemma fullStep : scanNextToken before = .ok (some after) := by
  apply TracePrefixRuntimeFixture.result_eq_of_join
  native_decide
lemma afterAt : prefixAt input 5 = some after := by
  change (prefixAt input 4 >>= fun s => (scanNextToken s).toOption.join) = some after
  rw [beforeAt]
  change (scanNextToken before).toOption.join = some after
  rw [fullStep]
  rfl
lemma rows : 3 < after.indents.size := by native_decide
def seqLevel : Fin after.indents.size := ⟨2,by have := rows; omega⟩
def childLevel : Fin after.indents.size := ⟨3,rows⟩
lemma widths : width after seqLevel = 2 ∧ width after childLevel = 4 := by native_decide
lemma rowKind : after.indents[seqLevel].isSequence = false := by native_decide
lemma marks : L4YAML.Proofs.RegisterWitness.markedCols after = [0,4] := by native_decide
lemma opening : MapOpening after seqLevel childLevel seqSlot q :=
  .landed (by rw [widths.1,widths.2]; decide) (comments _ _)
    (by simpa only [widths.2] using four q.chars)
lemma keySyntax : TImplicitKey key colon [] := by
  refine .yamlKey key colon colon (.mk _ _ _ _ ?_ (.nil _)) (.none _)
  exact .nonIndicator _ _ _ _
    (by unfold isNsPlainSafe isNsChar; decide) (by decide)

/-- This is the original root-question/implicit-value source context, not
    the later current question route or a completed trace assumption. -/
lemma seqRoute (ending : SurfPos) (events : List Event)
    (filled : TSeqFill after seqLevel seqSlot ending events) :
    TLYamlStream start ending events := by
  have entry := implicit_sequence_trace_entry keySyntax (GLit.mk _ _) (comments _ _)
    (by simpa only [widths.1] using two dash.chars) (GLit.mk _ _) safe filled
  have map : TCompactMap 2 key ending events := by
    simpa only [widths.1,List.nil_append,List.append_nil] using
      TCompactMap.mk _ _ _ _ _ _ entry (TCompactMapTail.nil _ _)
  have keyBody : TBlockIndented 0 .blockOut first ending events :=
    .node _ _ _ _ _ (compactMap_to_blockNode (by decide) (comments _ _) (two key.chars) map)
  have outer : TCompactMap 0 start ending events := by
    simpa using TCompactMap.mk _ _ _ _ _ _
      (TBlockMapEntry.explicitEmpty _ _ _ _ _ (GLit.mk _ _) keyBody) (TCompactMapTail.nil _ _)
  have node : TBlockNode 0 .blockIn start ending events := compactMap_to_blockNode (by decide)
    (L4YAML.Proofs.StreamAccum.sslComments_refl_of_col0 rfl) (.zero _) outer
  simpa using TLYamlStream.single start start ending ending events [] (.nil _)
    (TOpt.some _ _ _ (TLAnyDocument.bare _ _ _ (TLBareDocument.mk _ _ _ node))) (TStar.nil _)

lemma emptyStream : TLYamlStream start start [] := by
  simpa using TLYamlStream.single start start start start [] [] (.nil _) (.none _) (.nil _)
lemma actualEvents : L4YAML.Proofs.Serialization.TokenEvents.goOut prepared.tokens.toList [] = ([],[]) := by
  native_decide
lemma actualState : DocBridge.TSLYamlStream start prepared start [] [] [] := ⟨emptyStream,actualEvents⟩
lemma floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor after (width after childLevel+1) := by
  unfold L4YAML.Proofs.PreprocessIndentStable.IndentFloor
  native_decide
lemma next : L4YAML.Proofs.StreamAccum.NextIsSep after :=
  L4YAML.Proofs.StreamAccum.dispatchBlock_question_next noFlow peek dispatch
lemma producer : ∃ slot, GLit '?' q slot ∧ ScannerSurfCorr after slot ∧
    DocBridge.TSLYamlStream start after start [] [] [] ∧
    StreamBridge.TPendingNode start after false start slot [] [] [] := by
  apply sequence_question_step_from_history actualState corr peek dispatch
    (prior := []) (past := []) (fun e ev fill => by simpa using seqRoute e ev fill)
    opening (TStar.nil q) rfl floor next

lemma sourceSlot : ParentSlot start qSlot after childLevel := by
  have preparedRows : 2 < prepared.indents.size := by native_decide
  let parent : Fin prepared.indents.size := ⟨2,preparedRows⟩
  let root : Fin prepared.indents.size := ⟨1,by omega⟩
  have parentWidth : width prepared parent = 2 := by native_decide +revert
  have rootWidth : width prepared root = 0 := by native_decide +revert
  have preparedMarks : L4YAML.Proofs.RegisterWitness.markedCols prepared = [0] := by native_decide
  have oldBundle := OwnerRowGeometryFixture.prefix_bundle beforeAt
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono prepEq oldBundle.mono
  have originalRoot : ParentSlot start first prepared root :=
    root_question (by native_decide +revert) (by native_decide +revert)
      (by intro c _ bound; rw [rootWidth] at bound ⊢; omega)
      rfl (by simpa only [rootWidth] using SIndent.zero start) (.mk _ _)
  have firstOpening : MapOpening prepared root parent first key :=
    .landed (by rw [rootWidth,parentWidth]; decide) (comments _ _)
      (by simpa only [parentWidth] using two key.chars)
  have source : SeqSlot start seqSlot prepared parent :=
    implicit_value_indentless originalRoot firstOpening (.nil _) BareSequenceQuestionFixture.parsed
      (.mk _ _) (comments _ _) (by simpa only [parentWidth] using two dash.chars) (.mk _ _) safe mono rfl
      (by rw [parentWidth,preparedMarks]; decide)
  have slots := (L4YAML.Proofs.PendingKeySound.preprocess_sound prepEq oldBundle.sound oldBundle.mono).slots
  have base := L4YAML.Proofs.IndentStackBase.preprocess_base prepEq oldBundle.base
  have top : prepared.currentIndent ≤ (prepared.col : Int) := by native_decide
  have proper : width prepared parent < prepared.col := by rw [parentWidth]; native_decide
  have kept : SeqSlot start seqSlot after seqLevel := source.scanKey noFlow
    (L4YAML.Proofs.StreamAccum.dispatchBlock_question_scanKey dispatch) slots base top rfl proper
  exact kept.throughMapPrefixQuestion opening (by native_decide)
    (OwnerRowGeometryFixture.prefix_bundle afterAt).mono rfl (.nil _) (.mk _ _)
lemma combined : prefixAt input 5 = some after ∧ StreamBridge.TDepth0 start after ∧
    ParentSlot start qSlot after childLevel := by
  obtain ⟨slot,_,atSlot,state,pending⟩ := producer
  exact ⟨afterAt,⟨false,start,slot,[],[],[],state,pending,atSlot,nofun⟩,sourceSlot⟩

lemma combinedReceipt (tokens : Array (Positioned YamlToken))
    (accepted : scan input = .ok tokens) :
    StreamBridge.TDepth0 start after ∧ ParentSlot start qSlot after childLevel ∧ RunReceipt tokens after :=
  ⟨combined.2.1,combined.2.2,prefix_receipt accepted afterAt⟩

#print axioms seqRoute
#print axioms producer
#print axioms combined
#print axioms prefix_receipt
#print axioms combinedReceipt
end SequenceTraceRuntimeFixture
