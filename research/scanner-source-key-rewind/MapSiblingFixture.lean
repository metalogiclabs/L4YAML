import MapSibling
import QuestionSwitchFixture
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.StreamAccum.PointerRoute L4YAML.Proofs.RegisterWitness
open L4YAML.Proofs.NodeProduction
open QuestionSwitchFixture
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace MapSiblingFixture
local instance (a b : SurfPos) : Decidable (a = b) := PrefixOwner.positionEq a b
abbrev oldQ : SurfPos := ⟨'?'::inner.chars,4⟩
lemma originalParent : Slot start middle [2,0] 2 true :=
  downQuestion (rootQuestion rfl (.zero _) (.mk _ _))
    (.succ _ _ _ _ (.zero _)) (.mk _ _)
lemma opening : PrefixOwner.MapOpening 2 middle 4 oldQ :=
  .compact (.succ _ _ _ _ (.zero _))
lemma previous : SBlockMapEntry 4 oldQ qLine :=
  .explicit _ _ _ _ _ _ _ (.mk _ _) (.empty _ _ _ _ comments) atColumn (.mk _ _) wBlock
lemma history : MapPrefix 4 oldQ q :=
  MapPrefix.push (.nil _) previous
    (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.zero _)))))
lemma returnedSlot : Slot start qSlot [4,2,0] 4 true :=
  throughMapPrefixQuestion originalParent opening history (.mk _ _)
lemma coverAtH : ∀ x ∈ markedCols nextSc, x ∈ [4,2,0] := by
  intro x mark
  rw [nextMarks] at mark
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mark ⊢
  rcases mark with rfl | rfl | rfl <;> simp
lemma allOwnersAtH : ∀ x ∈ markedCols nextSc,
    ContentOwnership.At start nextGram nextSc x := by
  have owners := returnedSlot.owners nextGram nextSc (fun x hm _ => coverAtH x hm) nextKey
  exact fun x hm => owners x (coverAtH x hm)

lemma valueSlot : Slot start iSlot [2,0] 4 true :=
  hEnds ▸ throughMapPrefixValue originalParent opening history (.mk _ _)
    hRead.key hRead.colon.indent hRead.colon.literal
abbrev iGram : SurfPos := ⟨'\n'::tailEnd.chars,7⟩
def afterI : ScannerState := (stateAt 9).getD (ScannerState.mk' input)
lemma iReached : (stateAt 9).isSome = true := by native_decide
lemma iCursor : readCursor afterI = iGram := by native_decide
lemma iMarks : markedCols afterI = [0,2] := by native_decide
lemma iComplete : ∀ e, SSLComments iGram e → SBlockIndented 4 .blockOut iSlot e := by
  intro e ws
  refine .node 4 .blockOut iSlot e
    (.flowInBlock 5 .blockOut iSlot ⟨'i'::iGram.chars,6⟩ iGram e ?_ ?_ ws)
  · exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
  · refine .content _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ ?_ (.nil _)) (.nil _)))
    exact .nonIndicator _ _ _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide)
lemma coverAfterI : ∀ x ∈ markedCols afterI, x ∈ [2,0] := by
  intro x mark
  rw [iMarks] at mark
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mark ⊢
  exact mark.elim Or.inr Or.inl
lemma allOwnersAfterI : ∀ x ∈ markedCols afterI,
    ContentOwnership.At start iGram afterI x := by
  have owners := valueSlot.owners iGram afterI (fun x hm _ => coverAfterI x hm) iComplete
  exact fun x hm => owners x (coverAfterI x hm)
lemma iComments : SSLComments iGram tailEnd :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
lemma outerRoute : ExplValueLine start 0 yEnd := by
  have owner := allOwnersAfterI 2 (by rw [iMarks]; decide)
  exact owner.colonAncestorReturn iComments
    (.succ _ _ _ _ (.succ _ _ _ _ (.zero _))) (.mk _ _) 0
    (by rw [iMarks]; decide) (by decide) yEnd yBlock yEnd (.nil _ _)
abbrev zSlot : SurfPos := ⟨" z\n".toList,1⟩
abbrev eof : SurfPos := ⟨[],0⟩
def zRead := (firstEntry 0 zSlot.chars 1).get (by native_decide)
lemma zEnds : (⟨zRead.next,0⟩ : SurfPos) = eof := by native_decide
lemma zBlock : SBlockIndented 0 .blockOut zSlot eof :=
  zEnds ▸ SBlockIndented_blockIn_to_blockOut zRead.entry
lemma grammar : SLYamlStream start eof :=
  (outerRoute _ _ (.zero _) (.mk _ _) eof zBlock).close

#print axioms originalParent
#print axioms returnedSlot
#print axioms allOwnersAtH
#print axioms allOwnersAfterI
#print axioms grammar
end MapSiblingFixture
