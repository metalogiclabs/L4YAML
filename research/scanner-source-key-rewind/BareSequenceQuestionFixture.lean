import SequenceMapPrefix
import OwnerRowGeometryFixture
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.NodeProduction
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace BareSequenceQuestionFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
abbrev eof : SurfPos := ⟨[],0⟩
abbrev bGram : SurfPos := ⟨['\n'],3⟩
abbrev bSlot : SurfPos := ⟨' '::'b'::bGram.chars,1⟩
abbrev rootColon : SurfPos := ⟨':'::bSlot.chars,0⟩
abbrev iGram : SurfPos := ⟨'\n'::rootColon.chars,7⟩
abbrev iSlot : SurfPos := ⟨' '::'i'::iGram.chars,5⟩
abbrev childColon : SurfPos := ⟨':'::iSlot.chars,4⟩
abbrev childLine : SurfPos := ⟨' '::' '::' '::' '::childColon.chars,0⟩
abbrev hGram : SurfPos := ⟨'\n'::childLine.chars,7⟩
abbrev qSlot : SurfPos := ⟨' '::'h'::hGram.chars,5⟩
abbrev q : SurfPos := ⟨'?'::qSlot.chars,4⟩
abbrev qLine : SurfPos := ⟨' '::' '::' '::' '::q.chars,0⟩
abbrev seqSlot : SurfPos := ⟨'\n'::qLine.chars,3⟩
abbrev dash : SurfPos := ⟨'-'::seqSlot.chars,2⟩
abbrev seqLine : SurfPos := ⟨' '::' '::dash.chars,0⟩
abbrev value : SurfPos := ⟨'\n'::seqLine.chars,4⟩
abbrev colon : SurfPos := ⟨':'::value.chars,3⟩
abbrev key : SurfPos := ⟨'k'::colon.chars,2⟩
abbrev keyLine : SurfPos := ⟨' '::' '::key.chars,0⟩
abbrev first : SurfPos := ⟨'\n'::keyLine.chars,1⟩
abbrev start : SurfPos := ⟨'?'::first.chars,0⟩
abbrev input := String.ofList start.chars

lemma comments (cs : List Char) (col : Nat) : SSLComments ⟨'\n'::cs,col⟩ ⟨cs,0⟩ :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
lemma two (cs : List Char) : SIndent 2 ⟨' '::' '::cs,0⟩ ⟨cs,2⟩ :=
  .succ _ _ _ _ (.succ _ _ _ _ (.zero _))
lemma four (cs : List Char) : SIndent 4 ⟨' '::' '::' '::' '::cs,0⟩ ⟨cs,4⟩ :=
  .succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.zero _))))
lemma parsed : SImplicitKey key colon := by
  refine .yamlKey key colon colon (.mk _ _ _ _ ?_ (.nil _)) (.none _)
  exact .nonIndicator _ _ _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide)
lemma safe : GNot SNsChar seqSlot := by
  intro ending char
  cases char with
  | mk _ _ _ prop => exact prop.1 (by decide)
lemma hComplete (e) (ws : SSLComments hGram e) : SBlockIndented 4 .blockOut qSlot e :=
  OwnerMapPrefixFixture.plainBlock 4 'h' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) e ws
lemma iComplete (e) (ws : SSLComments iGram e) : SBlockIndented 4 .blockOut iSlot e :=
  OwnerMapPrefixFixture.plainBlock 4 'i' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) e ws

lemma reached : (prefixAt input 6).isSome := by native_decide
def state : ScannerState := (prefixAt input 6).get reached
lemma rows : 3 < state.indents.size := by native_decide
def root : Fin state.indents.size := ⟨1,by have := rows; omega⟩
def mapping : Fin state.indents.size := ⟨2,by have := rows; omega⟩
def child : Fin state.indents.size := ⟨3,rows⟩
lemma widths : width state root = 0 ∧ width state mapping = 2 ∧ width state child = 4 := by native_decide
lemma rootKind : state.indents[root].isSequence = false := by native_decide
lemma seqRowKind : state.indents[mapping].isSequence = false := by native_decide
lemma childKind : state.indents[child].isSequence = false := by native_decide
lemma nonnegative : 0 ≤ state.indents[root].column := by native_decide
lemma marks : L4YAML.Proofs.RegisterWitness.markedCols state = [0,4] := by native_decide
lemma cursor : TracePrefixRuntimeFixture.cursor state = hGram := by native_decide
lemma accepts : (scan input).isOk = true := by native_decide
lemma mono : L4YAML.Proofs.IndentStackMono.Mono state :=
  (OwnerRowGeometryFixture.prefix_bundle (TracePrefixRuntimeFixture.option_get_eq (prefixAt input 6) reached)).mono
lemma rootSlot : ParentSlot start first state root :=
  root_question nonnegative rootKind (by intro c _ bound; rw [widths.1] at bound ⊢; omega)
    rfl (by simpa only [widths.1] using SIndent.zero start) (.mk _ _)
lemma firstOpening : MapOpening state root mapping first key :=
  .landed (by rw [widths.1,widths.2.1]; decide) (comments _ _)
    (by simpa only [widths.2.1] using two key.chars)
lemma seqSource : SeqSlot start seqSlot state mapping :=
  implicit_value_indentless rootSlot firstOpening (.nil _) parsed (.mk _ _) (comments _ _)
    (by simpa only [widths.2.1] using two dash.chars) (.mk _ _) safe mono rfl
    (by rw [widths.2.1,marks]; decide)
lemma childOpening : MapOpening state mapping child seqSlot q :=
  .landed (by rw [widths.2.1,widths.2.2]; decide) (comments _ _)
    (by simpa only [widths.2.2] using four q.chars)
lemma questionSlot : ParentSlot start qSlot state child :=
  seqSource.throughMapPrefixQuestion childOpening childKind mono rfl (.nil _) (.mk _ _)
lemma allOwnersAtH : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols state, Owner start hGram state c := by
  apply questionSlot.owners
  · intro c mark
    rw [marks] at mark
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mark
    rw [widths.2.2]
    rcases mark with rfl | rfl <;> omega
  · intro e ws
    simpa only [Fill,childKind,Bool.false_eq_true,↓reduceIte,widths.2.2] using hComplete e ws

lemma iReached : (prefixAt input 8).isSome := by native_decide
def afterI : ScannerState := (prefixAt input 8).get iReached
lemma iRows : 3 < afterI.indents.size := by native_decide
def mappingI : Fin afterI.indents.size := ⟨2,by have := iRows; omega⟩
def childI : Fin afterI.indents.size := ⟨3,iRows⟩
lemma iWidths : width afterI mappingI = 2 ∧ width afterI childI = 4 := by native_decide
lemma iKind : afterI.indents[childI].isSequence = false := by native_decide
lemma iMarks : L4YAML.Proofs.RegisterWitness.markedCols afterI = [0] := by native_decide
lemma iCursor : TracePrefixRuntimeFixture.cursor afterI = iGram := by native_decide
lemma sameSeqRow : afterI.indents[mappingI] = state.indents[mapping] := by native_decide
lemma iMono : L4YAML.Proofs.IndentStackMono.Mono afterI :=
  (OwnerRowGeometryFixture.prefix_bundle (TracePrefixRuntimeFixture.option_get_eq (prefixAt input 8) iReached)).mono
lemma seqAfterI : SeqSlot start seqSlot afterI mappingI := by
  apply seqSource.reindex sameSeqRow
  intro c mark _
  rw [iMarks] at mark
  simp only [List.mem_singleton] at mark
  subst c
  rw [marks]; decide
lemma childOpeningI : MapOpening afterI mappingI childI seqSlot q :=
  .landed (by rw [iWidths.1,iWidths.2]; decide) (comments _ _)
    (by simpa only [iWidths.2] using four q.chars)
lemma valueSlot : ParentSlot start iSlot afterI childI :=
  seqAfterI.throughMapPrefixValue childOpeningI iKind iMono rfl
    (by rw [iWidths.2,iMarks]; decide) (.nil _) (.mk _ _)
    (by simpa only [iWidths.2] using hComplete _ (comments _ _))
    (by simpa only [iWidths.2] using four childColon.chars) (.mk _ _)
lemma ownersAfterI : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols afterI, Owner start iGram afterI c := by
  apply valueSlot.owners
  · intro c mark
    rw [iMarks] at mark
    simp only [List.mem_singleton] at mark
    subst c
    rw [iWidths.2]; decide
  · intro e ws
    simpa only [Fill,iKind,Bool.false_eq_true,↓reduceIte,iWidths.2] using iComplete e ws
lemma bBlock : SBlockIndented 0 .blockOut bSlot eof :=
  OwnerMapPrefixFixture.plainBlock 0 'b' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) _ (comments _ _)
lemma grammar : SLYamlStream start eof := by
  obtain ⟨question,slot,lit,keyBody,close,_⟩ := ownersAfterI 0 (by rw [iMarks]; decide)
  exact close eof (.explicit _ _ _ _ _ _ _ lit (keyBody rootColon (comments _ _))
    (.zero _) (.mk _ _) bBlock) eof (.nil _ _)

lemma valuePaid0 : ExplValueLine start 0 rootColon :=
  seqAfterI.map_value_ancestors childOpeningI (.nil _) iMono rfl (.mk _ _)
    (by simpa only [iWidths.2] using hComplete _ (comments _ _))
    (by simpa only [iWidths.2] using four childColon.chars) (.mk _ _)
    0 (by rw [iMarks]; decide) (by rw [iWidths.2]; decide) rootColon
    (by simpa only [iWidths.2] using iComplete _ (comments _ _)) rootColon (.nil _ _)
lemma grammarViaPacket : SLYamlStream start eof :=
  (valuePaid0 _ _ (.zero _) (.mk _ _) eof bBlock).close

#print axioms questionSlot
#print axioms allOwnersAtH
#print axioms ownersAfterI
#print axioms grammar
#print axioms grammarViaPacket
end BareSequenceQuestionFixture
