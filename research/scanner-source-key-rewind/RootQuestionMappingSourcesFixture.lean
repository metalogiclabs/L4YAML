import RootQuestionMappingSources
import SequenceTraceRuntimeFixture
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum OwnerSource
namespace RootQuestionMappingSourcesFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
abbrev eof : SurfPos := ⟨[],0⟩
abbrev bGram : SurfPos := ⟨['\n'],5⟩
abbrev valueSlot : SurfPos := ⟨' '::'b'::bGram.chars,3⟩
abbrev colon : SurfPos := ⟨':'::valueSlot.chars,2⟩
abbrev valueLine : SurfPos := ⟨' '::' '::colon.chars,0⟩
abbrev aGram : SurfPos := ⟨'\n'::valueLine.chars,5⟩
abbrev keySlot : SurfPos := ⟨' '::'a'::aGram.chars,3⟩
abbrev question : SurfPos := ⟨'?'::keySlot.chars,2⟩
abbrev start : SurfPos := ⟨' '::' '::question.chars,0⟩
abbrev input := String.ofList start.chars
lemma two (cs : List Char) : SIndent 2 ⟨' '::' '::cs,0⟩ ⟨cs,2⟩ :=
  .succ _ _ _ _ (.succ _ _ _ _ (.zero _))
lemma comments (cs : List Char) (col : Nat) : SSLComments ⟨'\n'::cs,col⟩ ⟨cs,0⟩ :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
abbrev seed := StreamBridge.scanSeed input
lemma prepFound : (scanNextToken_preprocess seed).toOption.join.isSome := by native_decide
def prepPair := (scanNextToken_preprocess seed).toOption.join.get prepFound
def prepared := prepPair.1
lemma prepChar : prepPair.2 = '?' := by native_decide
lemma prepEq : scanNextToken_preprocess seed = .ok (some (prepared,'?')) := by
  have actual := TracePrefixRuntimeFixture.result_get_eq (scanNextToken_preprocess seed) prepFound
  change scanNextToken_preprocess seed = .ok (some (prepared,prepPair.2)) at actual
  rw [prepChar] at actual
  exact actual
lemma atQuestion : TracePrefixRuntimeFixture.cursor prepared = question := by native_decide
lemma corr : ScannerSurfCorr prepared question := by
  obtain ⟨_,_,p,_,_,_,_,_,initial,_⟩ := (StreamBridge.scanSeed_depth0 input).2.1
  obtain ⟨q,actual⟩ := scanNextToken_preprocess_corr seed p initial prepared '?' prepEq
  exact ((TracePrefixRuntimeFixture.cursor_eq actual).symm.trans atQuestion) ▸ actual
def dispatchState : ScannerState := if prepared.allowDirectives then
  {prepared with allowDirectives := false,documentEverStarted := true} else prepared
lemma dispatchCorr : ScannerSurfCorr dispatchState question := corr_of_allowDirectives_update corr
lemma peek : dispatchState.peek? = some '?' := by native_decide
lemma block : dispatchState.inFlow = false := by native_decide
lemma emptyIndents : dispatchState.indents = #[{column := -1,isSequence := false}] := by native_decide
lemma emptyMarks : dispatchState.pendingKeys = #[none] := by native_decide
lemma column : dispatchState.col = 2 := by native_decide
lemma found : (scanNextToken_dispatchBlockIndicators dispatchState '?').toOption.join.isSome := by native_decide
def after := (scanNextToken_dispatchBlockIndicators dispatchState '?').toOption.join.get found
lemma dispatch : scanNextToken_dispatchBlockIndicators dispatchState '?' = .ok (some after) :=
  TracePrefixRuntimeFixture.result_get_eq _ _
lemma fullStep : scanNextToken seed = .ok (some after) := by
  apply TracePrefixRuntimeFixture.result_eq_of_join
  native_decide
lemma afterAt : prefixAt input 1 = some after := by
  change (scanNextToken seed).toOption.join = some after
  rw [fullStep]; rfl
lemma rows : 1 < after.indents.size := by native_decide
def child : Fin after.indents.size := ⟨1,rows⟩
lemma width : OwnerSource.width after child = 2 := by native_decide
lemma kind : after.indents[child].isSequence = false := by native_decide
lemma marks : L4YAML.Proofs.RegisterWitness.markedCols after = [2] := by native_decide
lemma producer : MappingSources start after ∧
    ∃ slot, GLit '?' question slot ∧ ScannerSurfCorr after slot ∧
      MapSource start question after child ∧ ParentSlot start slot after child :=
  root_question_sources emptyIndents emptyMarks dispatchCorr peek block dispatch rfl (.nil _)
    (by simpa only [column] using two question.chars) rfl

lemma emptyStream : TLYamlStream start start [] := by
  simpa using TLYamlStream.single start start start start [] [] (.nil _) (.none _) (.nil _)
lemma events : L4YAML.Proofs.Serialization.TokenEvents.goOut dispatchState.tokens.toList [] = ([],[]) := by native_decide
lemma state : DocBridge.TSLYamlStream start dispatchState start [] [] [] := ⟨emptyStream,events⟩
lemma route (e : SurfPos) (ev : List Event) (entry : TBlockMapEntry 2 question e ev) :
    TLYamlStream start e ev := by
  have body : TCompactMap 2 question e ev := by
    simpa using TCompactMap.mk _ _ _ _ _ _ entry (TCompactMapTail.nil _ _)
  have node : TBlockNode 0 .blockIn start e ev := compactMap_to_blockNode (by decide)
    (sslComments_refl_of_col0 rfl) (two question.chars) body
  simpa using TLYamlStream.single start start e e ev [] (.nil _)
    (TOpt.some _ _ _ (TLAnyDocument.bare _ _ _ (TLBareDocument.mk _ _ _ node))) (TStar.nil _)
lemma floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor after 3 := by
  unfold L4YAML.Proofs.PreprocessIndentStable.IndentFloor
  native_decide
lemma traceProducer : StreamBridge.TDepth0 start after := by
  obtain ⟨slot,_,atSlot,afterState,pending⟩ := StreamBridge.TPendingNode.question_step state dispatchCorr peek dispatch
    route floor (dispatchBlock_question_next block peek dispatch)
  exact ⟨false,start,slot,[],[],[],afterState,pending,atSlot,nofun⟩
lemma combined : StreamBridge.TDepth0 start after ∧ MappingSources start after ∧
    ∃ slot, GLit '?' question slot ∧ ScannerSurfCorr after slot ∧
      MapSource start question after child ∧ ParentSlot start slot after child :=
  ⟨traceProducer,producer⟩

lemma keyBody : SBlockIndented 2 .blockOut keySlot valueLine :=
  OwnerMapPrefixFixture.plainBlock 2 'a' _ _ (by unfold isNsPlainSafe isNsChar; decide)
    (by decide) _ (comments _ _)
lemma valueBody : SBlockIndented 2 .blockOut valueSlot eof :=
  OwnerMapPrefixFixture.plainBlock 2 'b' _ _ (by unfold isNsPlainSafe isNsChar; decide)
    (by decide) _ (comments _ _)
lemma createdSlotPays : SLYamlStream start eof := by
  obtain ⟨slot,token,_,_,source⟩ := producer.2
  have equal : slot = keySlot := by cases token; rfl
  subst slot
  have fill : Fill after child keySlot valueLine := by
    simpa only [Fill,kind,Bool.false_eq_true,↓reduceIte,width] using keyBody
  have payment := source.resume valueLine fill 2 (by rw [marks]; decide) (by rw [width]; exact Nat.le_refl _)
  exact (payment _ _ (two colon.chars) (.mk _ _) eof valueBody).close
lemma accepted : (scan input).isOk = true ∧ (L4YAML.TokenParser.parseYaml input).isOk = true := by native_decide

#print axioms producer
#print axioms combined
#print axioms createdSlotPays
end RootQuestionMappingSourcesFixture
