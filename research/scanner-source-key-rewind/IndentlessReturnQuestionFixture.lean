import IndentlessSequenceSource
import OwnerContinuation
import OwnerRowGeometryFixture
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.NodeProduction
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace IndentlessReturnQuestionFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
abbrev eof : SurfPos := ⟨[],0⟩
abbrev bGram : SurfPos := ⟨['\n'],3⟩
abbrev bSlot : SurfPos := ⟨' '::'b'::bGram.chars,1⟩
abbrev rootColon : SurfPos := ⟨':'::bSlot.chars,0⟩
abbrev iGram : SurfPos := ⟨'\n'::rootColon.chars,5⟩
abbrev iSlot : SurfPos := ⟨' '::'i'::iGram.chars,3⟩
abbrev currentColon : SurfPos := ⟨':'::iSlot.chars,2⟩
abbrev currentLine : SurfPos := ⟨' '::' '::currentColon.chars,0⟩
abbrev hGram : SurfPos := ⟨'\n'::currentLine.chars,5⟩
abbrev qSlot : SurfPos := ⟨' '::'h'::hGram.chars,3⟩
abbrev q : SurfPos := ⟨'?'::qSlot.chars,2⟩
abbrev qLine : SurfPos := ⟨' '::' '::q.chars,0⟩
abbrev aGram : SurfPos := ⟨'\n'::qLine.chars,5⟩
abbrev seqSlot : SurfPos := ⟨' '::'a'::aGram.chars,3⟩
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
lemma parsed : SImplicitKey key colon := by
  refine .yamlKey key colon colon (.mk _ _ _ _ ?_ (.nil _)) (.none _)
  exact .nonIndicator _ _ _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide)
lemma safe : GNot SNsChar seqSlot := by
  intro ending char
  cases char with
  | mk _ _ _ prop => exact prop.2.1 (by decide)
lemma aBlock : SBlockIndented 2 .blockIn seqSlot qLine := by
  refine .node 2 .blockIn seqSlot qLine
    (.flowInBlock 3 .blockIn seqSlot ⟨'a'::aGram.chars,4⟩ aGram qLine ?_ ?_ (comments _ _))
  · exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
  · refine .content _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ ?_ (.nil _)) (.nil _)))
    exact .nonIndicator _ _ _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide)
lemma hComplete (e) (ws : SSLComments hGram e) : SBlockIndented 2 .blockOut qSlot e :=
  OwnerMapPrefixFixture.plainBlock 2 'h' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) e ws
lemma iComplete (e) (ws : SSLComments iGram e) : SBlockIndented 2 .blockOut iSlot e :=
  OwnerMapPrefixFixture.plainBlock 2 'i' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) e ws

lemma reached : (prefixAt input 7).isSome := by native_decide
def state : ScannerState := (prefixAt input 7).get reached
lemma rows : 2 < state.indents.size := by native_decide
def root : Fin state.indents.size := ⟨1,by have := rows; omega⟩
def mapping : Fin state.indents.size := ⟨2,rows⟩
lemma widths : width state root = 0 ∧ width state mapping = 2 := by native_decide
lemma rootKind : state.indents[root].isSequence = false := by native_decide
lemma mapKind : state.indents[mapping].isSequence = false := by native_decide
lemma nonnegative : 0 ≤ state.indents[root].column := by native_decide
lemma marks : L4YAML.Proofs.RegisterWitness.markedCols state = [0,2] := by native_decide
lemma cursor : TracePrefixRuntimeFixture.cursor state = hGram := by native_decide
lemma accepts : (scan input).isOk = true := by native_decide
lemma mono : L4YAML.Proofs.IndentStackMono.Mono state :=
  (OwnerRowGeometryFixture.prefix_bundle (TracePrefixRuntimeFixture.option_get_eq (prefixAt input 7) reached)).mono
lemma rootSlot : ParentSlot start first state root :=
  root_question nonnegative rootKind (by intro c _ bound; rw [widths.1] at bound ⊢; omega)
    rfl (by simpa only [widths.1] using SIndent.zero start) (.mk _ _)
lemma opening : MapOpening state root mapping first key :=
  .landed (by rw [widths.1,widths.2]; decide) (comments _ _) (by simpa only [widths.2] using two key.chars)
lemma previous : SBlockMapEntry (width state mapping) key qLine :=
  implicit_sequence_entry parsed (.mk _ _) (comments _ _)
    (by simpa only [widths.2] using two dash.chars) (.mk _ _) safe
    ⟨qLine,by simpa only [widths.2] using aBlock,.nil _ _⟩
lemma history : MapPrefix state mapping key q :=
  MapPrefix.push (.nil _) previous (by simpa only [widths.2] using two q.chars)
lemma returnedSlot : ParentSlot start qSlot state mapping :=
  throughMapPrefixQuestion rootSlot opening mapKind (adjacent_ancestors mono rfl) history (.mk _ _)
lemma allOwnersAtH : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols state, Owner start hGram state c := by
  apply returnedSlot.owners
  · intro c mark
    rw [marks] at mark
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mark
    rw [widths.2]
    rcases mark with rfl | rfl <;> omega
  · intro e ws
    simpa only [Fill,mapKind,Bool.false_eq_true,↓reduceIte,widths.2] using hComplete e ws

lemma iReached : (prefixAt input 9).isSome := by native_decide
def afterI : ScannerState := (prefixAt input 9).get iReached
lemma iRows : 2 < afterI.indents.size := by native_decide
def rootI : Fin afterI.indents.size := ⟨1,by have := iRows; omega⟩
def mappingI : Fin afterI.indents.size := ⟨2,iRows⟩
lemma iWidths : width afterI rootI = 0 ∧ width afterI mappingI = 2 := by native_decide
lemma iKind : afterI.indents[mappingI].isSequence = false := by native_decide
lemma iMarks : L4YAML.Proofs.RegisterWitness.markedCols afterI = [0] := by native_decide
lemma iCursor : TracePrefixRuntimeFixture.cursor afterI = iGram := by native_decide
lemma sameRoot : afterI.indents[rootI] = state.indents[root] := by native_decide
lemma iMono : L4YAML.Proofs.IndentStackMono.Mono afterI :=
  (OwnerRowGeometryFixture.prefix_bundle (TracePrefixRuntimeFixture.option_get_eq (prefixAt input 9) iReached)).mono
lemma rootAtI : ParentSlot start first afterI rootI := by
  apply rootSlot.reindex sameRoot
  intro c mark _
  rw [iMarks] at mark
  simp only [List.mem_singleton] at mark
  subst c
  rw [marks]; decide
lemma openingI : MapOpening afterI rootI mappingI first key :=
  .landed (by rw [iWidths.1,iWidths.2]; decide) (comments _ _) (by simpa only [iWidths.2] using two key.chars)
lemma historyI : MapPrefix afterI mappingI key q := by
  simpa only [MapPrefix,iWidths.2,widths.2] using history
lemma valueSlot : ParentSlot start iSlot afterI mappingI :=
  throughMapPrefixValue rootAtI openingI iKind
    (adjacent_value_ancestors iMono rfl (by rw [iWidths.2,iMarks]; decide)) historyI (.mk _ _)
    (by simpa only [iWidths.2] using hComplete _ (comments _ _))
    (by simpa only [iWidths.2] using two currentColon.chars) (.mk _ _)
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
  map_value_ancestors rootAtI openingI historyI iMono rfl (.mk _ _)
    (by simpa only [iWidths.2] using hComplete _ (comments _ _))
    (by simpa only [iWidths.2] using two currentColon.chars) (.mk _ _)
    0 (by rw [iMarks]; decide) (by rw [iWidths.2]; decide) rootColon
    (by simpa only [iWidths.2] using iComplete _ (comments _ _)) rootColon (.nil _ _)
lemma grammarViaPacket : SLYamlStream start eof :=
  (valuePaid0 _ _ (.zero _) (.mk _ _) eof bBlock).close

#print axioms previous
#print axioms allOwnersAtH
#print axioms ownersAfterI
#print axioms grammar
#print axioms grammarViaPacket
end IndentlessReturnQuestionFixture
