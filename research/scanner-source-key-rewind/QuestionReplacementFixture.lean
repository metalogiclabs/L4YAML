import MapSource
import OwnerRowGeometryFixture
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf
open OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace QuestionReplacementFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
abbrev eof : SurfPos := ⟨[],0⟩
abbrev dGram : SurfPos := ⟨['\n'],3⟩
abbrev dSlot : SurfPos := ⟨' '::'d'::dGram.chars,1⟩
abbrev rootColon : SurfPos := ⟨':'::dSlot.chars,0⟩
abbrev cGram : SurfPos := ⟨'\n'::rootColon.chars,5⟩
abbrev cSlot : SurfPos := ⟨' '::'c'::cGram.chars,3⟩
abbrev colon : SurfPos := ⟨':'::cSlot.chars,2⟩
abbrev colonLine : SurfPos := ⟨' '::' '::colon.chars,0⟩
abbrev bGram : SurfPos := ⟨'\n'::colonLine.chars,5⟩
abbrev newSlot : SurfPos := ⟨' '::'b'::bGram.chars,3⟩
abbrev newQuestion : SurfPos := ⟨'?'::newSlot.chars,2⟩
abbrev newLine : SurfPos := ⟨' '::' '::newQuestion.chars,0⟩
abbrev aGram : SurfPos := ⟨'\n'::newLine.chars,5⟩
abbrev oldSlot : SurfPos := ⟨' '::'a'::aGram.chars,3⟩
abbrev firstQuestion : SurfPos := ⟨'?'::oldSlot.chars,2⟩
abbrev firstLine : SurfPos := ⟨' '::' '::firstQuestion.chars,0⟩
abbrev rootSlot : SurfPos := ⟨'\n'::firstLine.chars,1⟩
abbrev start : SurfPos := ⟨'?'::rootSlot.chars,0⟩
abbrev input := String.ofList start.chars
lemma comments (cs : List Char) (col : Nat) : SSLComments ⟨'\n'::cs,col⟩ ⟨cs,0⟩ :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
lemma two (cs : List Char) : SIndent 2 ⟨' '::' '::cs,0⟩ ⟨cs,2⟩ :=
  .succ _ _ _ _ (.succ _ _ _ _ (.zero _))
lemma aKey : SBlockIndented 2 .blockOut oldSlot newLine :=
  OwnerMapPrefixFixture.plainBlock 2 'a' _ _ (by unfold isNsPlainSafe isNsChar; decide)
    (by decide) _ (comments _ _)
lemma bKey (e) (ws : SSLComments bGram e) : SBlockIndented 2 .blockOut newSlot e :=
  OwnerMapPrefixFixture.plainBlock 2 'b' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) _ ws
lemma cValue : SBlockIndented 2 .blockOut cSlot rootColon :=
  OwnerMapPrefixFixture.plainBlock 2 'c' _ _ (by unfold isNsPlainSafe isNsChar; decide)
    (by decide) _ (comments _ _)
lemma dValue : SBlockIndented 0 .blockOut dSlot eof :=
  OwnerMapPrefixFixture.plainBlock 0 'd' _ _ (by unfold isNsPlainSafe isNsChar; decide)
    (by decide) _ (comments _ _)

lemma reached : (prefixAt input 3).isSome := by native_decide
def before := (prefixAt input 3).get reached
lemma beforeAt : prefixAt input 3 = some before := TracePrefixRuntimeFixture.option_get_eq _ _
lemma prepFound : (scanNextToken_preprocess before).toOption.join.isSome := by native_decide
def prepPair := (scanNextToken_preprocess before).toOption.join.get prepFound
def prepared := prepPair.1
lemma prepChar : prepPair.2 = '?' := by native_decide
lemma prepEq : scanNextToken_preprocess before = .ok (some (prepared,'?')) := by
  have actual := TracePrefixRuntimeFixture.result_get_eq (scanNextToken_preprocess before) prepFound
  change scanNextToken_preprocess before = .ok (some (prepared,prepPair.2)) at actual
  rw [prepChar] at actual
  exact actual
lemma found : (scanNextToken_dispatchBlockIndicators prepared '?').toOption.join.isSome := by native_decide
def after := (scanNextToken_dispatchBlockIndicators prepared '?').toOption.join.get found
lemma dispatch : scanNextToken_dispatchBlockIndicators prepared '?' = .ok (some after) :=
  TracePrefixRuntimeFixture.result_get_eq _ _
lemma fullStep : scanNextToken before = .ok (some after) := by
  apply TracePrefixRuntimeFixture.result_eq_of_join
  native_decide
lemma afterAt : prefixAt input 4 = some after := by
  change (prefixAt input 3 >>= fun s => (scanNextToken s).toOption.join) = some after
  rw [beforeAt]
  change (scanNextToken before).toOption.join = some after
  rw [fullStep]; rfl
lemma prepRows : 2 < prepared.indents.size := by native_decide
lemma rows : 2 < after.indents.size := by native_decide
def root : Fin prepared.indents.size := ⟨1,by have := prepRows; omega⟩
def mapBefore : Fin prepared.indents.size := ⟨2,prepRows⟩
def mapAfter : Fin after.indents.size := ⟨2,rows⟩
lemma widths : width prepared root = 0 ∧ width prepared mapBefore = 2 ∧ width after mapAfter = 2 := by
  native_decide
lemma marks : L4YAML.Proofs.RegisterWitness.markedCols prepared = [0] ∧
    L4YAML.Proofs.RegisterWitness.markedCols after = [0,2] := by native_decide
lemma replacement : before.pendingKeys[2]? = some (some 1) ∧
    prepared.pendingKeys[2]? = some none ∧ after.pendingKeys[2]? = some (some 2) := by
  native_decide
lemma actualCursor : TracePrefixRuntimeFixture.cursor prepared = newQuestion := by native_decide
lemma distinct : firstQuestion ≠ newQuestion := by decide
lemma mono : L4YAML.Proofs.IndentStackMono.Mono prepared :=
  L4YAML.Proofs.IndentStackMono.preprocess_mono prepEq (OwnerRowGeometryFixture.prefix_bundle beforeAt).mono
lemma rootParent : ParentSlot start rootSlot prepared root :=
  root_question (by native_decide) (by native_decide)
    (by intro c _ bound; rw [widths.1] at bound ⊢; omega)
    rfl (by simpa only [widths.1] using SIndent.zero start) (.mk _ _)
lemma opening : MapOpening prepared root mapBefore rootSlot firstQuestion :=
  .landed (by rw [widths.1,widths.2.1]; decide) (comments _ _)
    (by simpa only [widths.2.1] using two firstQuestion.chars)
lemma original : MapSource start firstQuestion prepared mapBefore :=
  .of_parent rootParent opening mono rfl
lemma oldRows : 2 < before.indents.size := by native_decide
def originalRoot : Fin before.indents.size := ⟨1,by have := oldRows; omega⟩
def originalLevel : Fin before.indents.size := ⟨2,oldRows⟩
lemma oldWidths : width before originalRoot = 0 ∧ width before originalLevel = 2 := by native_decide
lemma originalBefore : ∃ level : Fin before.indents.size,
    MapSource start firstQuestion before level ∧
    prepared.indents[mapBefore] = before.indents[level] := by
  have parent : ParentSlot start rootSlot before originalRoot :=
    root_question (by native_decide) (by native_decide)
      (by intro c _ bound; rw [oldWidths.1] at bound ⊢; omega)
      rfl (by simpa only [oldWidths.1] using SIndent.zero start) (.mk _ _)
  have opening : MapOpening before originalRoot originalLevel rootSlot firstQuestion :=
    .landed (by rw [oldWidths.1,oldWidths.2]; decide) (comments _ _)
      (by simpa only [oldWidths.2] using two firstQuestion.chars)
  exact ⟨originalLevel,.of_parent parent opening (OwnerRowGeometryFixture.prefix_bundle beforeAt).mono rfl,
    by native_decide⟩
lemma originalForward : MapSource start firstQuestion prepared mapBefore := by
  obtain ⟨level,source,row⟩ := originalBefore
  exact source.preprocess prepEq row
lemma transported : MapSource start firstQuestion after mapAfter := by
  have bundle := OwnerRowGeometryFixture.prefix_bundle beforeAt
  exact originalForward.scanKey (by native_decide)
    (dispatchBlock_question_scanKey dispatch)
    (L4YAML.Proofs.PendingKeySound.preprocess_sound prepEq bundle.sound bundle.mono).slots
    (L4YAML.Proofs.IndentStackBase.preprocess_base prepEq bundle.base)
    (by native_decide) rfl (by rw [widths.2.1]; native_decide)
lemma history : MapPrefix after mapAfter firstQuestion newQuestion := by
  apply MapPrefix.push (.nil _)
    (show SBlockMapEntry (width after mapAfter) firstQuestion newLine from ?_)
  · simpa only [widths.2.2] using two newQuestion.chars
  · simpa only [widths.2.2] using SBlockMapEntry.explicitEmpty _ _ _ _ (GLit.mk _ _) aKey
lemma newSlotSource : ParentSlot start newSlot after mapAfter :=
  transported.question (by native_decide) history (.mk _ _)

/-- The new question's own source position is explicit here, while the
    earlier empty-valued entry remains in the original mapping history. -/
lemma newQuestionRoute (v) (entry : SBlockMapEntry 2 newQuestion v)
    (e) (tail : SCompactMapTail 2 v e) : SLYamlStream start e :=
  transported.complete e (history.complete (widths.2.2.symm ▸ entry) (widths.2.2.symm ▸ tail))
lemma ancestorPaid : ExplValueLine start 0 rootColon := by
  apply transported.resume rootColon (history.complete
    (show SBlockMapEntry (width after mapAfter) newQuestion rootColon from ?_) (.nil _ _))
    0 (by rw [marks.2]; decide) (by rw [widths.2.2]; decide)
  simpa only [widths.2.2] using SBlockMapEntry.explicit _ _ _ _ _ _ _ (GLit.mk _ _)
    (bKey _ (comments _ _)) (two colon.chars) (GLit.mk _ _) cValue
lemma grammar : SLYamlStream start eof :=
  (ancestorPaid _ _ (.zero _) (.mk _ _) eof dValue).close
lemma accepted : (scan input).isOk = true := by native_decide

#print axioms transported
#print axioms newSlotSource
#print axioms newQuestionRoute
#print axioms ancestorPaid
#print axioms grammar
end QuestionReplacementFixture
