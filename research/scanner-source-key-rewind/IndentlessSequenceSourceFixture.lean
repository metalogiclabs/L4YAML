import IndentlessSequenceSource
import OwnerRowGeometryFixture
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.NodeProduction
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace IndentlessSequenceSourceFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
abbrev eof : SurfPos := ⟨[],0⟩
abbrev bGram : SurfPos := ⟨['\n'],3⟩
abbrev bSlot : SurfPos := ⟨' '::'b'::bGram.chars,1⟩
abbrev rootColon : SurfPos := ⟨':'::bSlot.chars,0⟩
abbrev aGram : SurfPos := ⟨'\n'::rootColon.chars,5⟩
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
  refine .yamlKey key colon colon ?_ (.none _)
  refine .mk _ _ _ _ ?_ (.nil _)
  exact .nonIndicator _ _ _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide)
lemma safe : GNot SNsChar seqSlot := by
  intro ending char
  cases char with
  | mk _ _ _ prop => exact prop.2.1 (by decide)
lemma aComplete (e) (ws : SSLComments aGram e) : SBlockIndented 2 .blockIn seqSlot e := by
  refine .node 2 .blockIn seqSlot e (.flowInBlock 3 .blockIn seqSlot ⟨'a'::aGram.chars,4⟩ aGram e ?_ ?_ ws)
  · exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
  · refine .content _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ ?_ (.nil _)) (.nil _)))
    exact .nonIndicator _ _ _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide)

lemma reached : (prefixAt input 4).isSome := by native_decide
def state : ScannerState := (prefixAt input 4).get reached
lemma rows : 2 < state.indents.size := by native_decide
def root : Fin state.indents.size := ⟨1,by have := rows; omega⟩
def mapping : Fin state.indents.size := ⟨2,rows⟩
lemma widths : width state root = 0 ∧ width state mapping = 2 := by native_decide
lemma rootKind : state.indents[root].isSequence = false := by native_decide
lemma topKind : state.indents[mapping].isSequence = false := by native_decide
lemma nonnegative : 0 ≤ state.indents[root].column := by native_decide
lemma marks : L4YAML.Proofs.RegisterWitness.markedCols state = [0] := by native_decide
lemma actualDash : state.tokens.back?.map (·.val) = some .blockEntry := by native_decide
lemma cursor : TracePrefixRuntimeFixture.cursor state = seqSlot := by native_decide
lemma accepts : (scan input).isOk = true := by native_decide
lemma mono : L4YAML.Proofs.IndentStackMono.Mono state :=
  (OwnerRowGeometryFixture.prefix_bundle (TracePrefixRuntimeFixture.option_get_eq (prefixAt input 4) reached)).mono
lemma rootSlot : ParentSlot start first state root :=
  root_question nonnegative rootKind (by intro c _ bound; rw [widths.1] at bound ⊢; omega)
    rfl (by simpa only [widths.1] using SIndent.zero start) (.mk _ _)
lemma opening : MapOpening state root mapping first key :=
  .landed (by rw [widths.1,widths.2]; decide) (comments _ _)
    (by simpa only [widths.2] using two key.chars)
lemma source : SeqSlot start seqSlot state mapping :=
  implicit_value_indentless rootSlot opening (.nil _) parsed (.mk _ _) (comments _ _)
    (by simpa only [widths.2] using two dash.chars) (.mk _ _) safe mono rfl
    (by rw [widths.2,marks]; decide)
lemma barePacket : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols state,
    ∀ v, SBlockIndented (width state mapping) .blockIn seqSlot v →
      ∀ e, SCompactSeqTail (width state mapping) v e → ExplValueLine start c e := by
  intro c mark v item e tail
  exact source.resume e ⟨v,item,tail⟩ c mark (by rw [marks] at mark; simp at mark; subst c; rw [widths.2]; decide)

lemma aReached : (prefixAt input 5).isSome := by native_decide
def afterA : ScannerState := (prefixAt input 5).get aReached
lemma aRows : 2 < afterA.indents.size := by native_decide
def mappingA : Fin afterA.indents.size := ⟨2,aRows⟩
lemma aWidth : width afterA mappingA = 2 := by native_decide
lemma aMarks : L4YAML.Proofs.RegisterWitness.markedCols afterA = [0] := by native_decide
lemma aCursor : TracePrefixRuntimeFixture.cursor afterA = aGram := by native_decide
lemma sameRow : afterA.indents[mappingA] = state.indents[mapping] := by native_decide
lemma sourceAfterA : SeqSlot start seqSlot afterA mappingA := by
  apply source.reindex sameRow
  intro c mark _
  simpa only [marks,aMarks] using mark
lemma ownersAfterA : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols afterA, Owner start aGram afterA c := by
  apply sourceAfterA.owners
  · intro c mark
    rw [aMarks] at mark
    simp only [List.mem_singleton] at mark
    subst c
    rw [aWidth]; decide
  · intro e ws
    refine ⟨e,?_,.nil _ _⟩
    simpa only [aWidth] using aComplete e ws

lemma bBlock : SBlockIndented 0 .blockOut bSlot eof :=
  OwnerMapPrefixFixture.plainBlock 0 'b' _ _ (by unfold isNsPlainSafe isNsChar; decide)
    (by decide) _ (comments _ _)
lemma grammar : SLYamlStream start eof := by
  obtain ⟨question,slot,lit,keyBody,close,_⟩ := ownersAfterA 0 (by rw [aMarks]; decide)
  exact close eof (.explicit _ _ _ _ _ _ _ lit (keyBody rootColon (comments _ _))
    (.zero _) (.mk _ _) bBlock) eof (.nil _ _)

#print axioms implicit_value_indentless
#print axioms barePacket
#print axioms ownersAfterA
#print axioms grammar
end IndentlessSequenceSourceFixture
