import QuestionSwitch
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.StreamAccum.PointerRoute
open L4YAML.Proofs.RegisterWitness
open L4YAML.Proofs.NodeProduction

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace QuestionSwitchFixture
local instance (a b : SurfPos) : Decidable (a = b) := PrefixOwner.positionEq a b
abbrev rest : List Char := " w\n    ? h\n    : i\n  : y\n: z\n".toList
abbrev value : SurfPos := ⟨rest,5⟩
abbrev colon : SurfPos := ⟨':'::rest,4⟩
abbrev line : SurfPos := ⟨' '::' '::' '::' '::':'::rest,0⟩
abbrev inner : SurfPos := ⟨'\n'::line.chars,5⟩
abbrev middle : SurfPos := ⟨' '::'?'::inner.chars,3⟩
abbrev first : SurfPos := ⟨' '::'?'::middle.chars,1⟩
abbrev start : SurfPos := ⟨'?'::first.chars,0⟩
abbrev input : String := String.ofList start.chars

def stateAt : Nat → Option ScannerState
  | 0 => some ((ScannerState.mk' input).emit .streamStart)
  | n+1 => do
    let before ← stateAt n
    (scanNextToken before).toOption.join

def sc : ScannerState := (stateAt 3).getD (ScannerState.mk' input)

lemma reached : (stateAt 3).isSome = true := by native_decide
lemma marks : markedCols sc = [0,2,4] := by native_decide
lemma fullScan : (scan input).isOk = true := by native_decide

lemma source : DocumentSlot start inner sc 4 true := by
  refine ⟨first,[0],0,true,[4,2,0],?_,?_,?_⟩
  · exact .question (.bare (.nil _) rfl) (.zero _) (.mk _ _)
  · exact .question (.succ _ _ _ _ (.zero _)) (.mk _ _)
      (.question (.succ _ _ _ _ (.zero _)) (.mk _ _) .stop)
  · intro x member
    rw [marks] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with rfl | rfl | rfl <;> simp

lemma complete : ∀ e, SSLComments inner e → Fill 4 inner e true :=
  fun _ ws => .empty _ _ _ _ ws

lemma comments : SSLComments inner line :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
lemma atColumn : SIndent 4 line colon :=
  .succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.zero _))))

lemma paid : ∀ x ∈ markedCols sc, x < 4 →
    ∀ v, SBlockIndented 4 .blockOut value v →
    ∀ e, SCompactMapTail 4 v e → ExplValueLine start x e := by
  apply source.colonAncestorReturn (by rw [marks]; decide) ?_ complete comments atColumn (.mk _ _)
  intro x member
  rw [marks] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl <;> omega

/- An actual nonempty width-4 tail and a real later width-2 colon. -/
abbrev qLine : SurfPos := ⟨"    ? h\n    : i\n  : y\n: z\n".toList,0⟩
abbrev qSlot : SurfPos := ⟨" h\n    : i\n  : y\n: z\n".toList,5⟩
abbrev q : SurfPos := ⟨'?'::qSlot.chars,4⟩
abbrev iSlot : SurfPos := ⟨" i\n  : y\n: z\n".toList,5⟩
abbrev tailEnd : SurfPos := ⟨"  : y\n: z\n".toList,0⟩
def wRead := (firstEntry 4 rest 5).get (by native_decide)
def hRead := (keyValue 4 qSlot).get (by native_decide)
def iRead := (firstEntry 4 iSlot.chars 5).get (by native_decide)
lemma wEnds : (⟨wRead.next,0⟩ : SurfPos) = qLine := by native_decide
lemma hEnds : hRead.colon.value = iSlot := by native_decide
lemma iEnds : (⟨iRead.next,0⟩ : SurfPos) = tailEnd := by native_decide
lemma wBlock : SBlockIndented 4 .blockOut value qLine :=
  wEnds ▸ SBlockIndented_blockIn_to_blockOut wRead.entry
lemma iBlock : SBlockIndented 4 .blockOut hRead.colon.value tailEnd := by
  rw [hEnds]
  exact iEnds ▸ SBlockIndented_blockIn_to_blockOut iRead.entry
lemma returnedEntry : SBlockMapEntry 4 q tailEnd :=
  .explicit _ _ _ _ _ _ _ (.mk _ _) hRead.key hRead.colon.indent hRead.colon.literal iBlock
lemma actualTail : SCompactMapTail 4 qLine tailEnd :=
  .cons _ _ _ _ _
    (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.zero _)))))
    returnedEntry (.nil _ _)
lemma nonemptyPayment : ExplValueLine start 2 tailEnd :=
  paid 2 (by rw [marks]; decide) (by decide) qLine wBlock tailEnd actualTail
abbrev ySlot : SurfPos := ⟨" y\n: z\n".toList,3⟩
abbrev yEnd : SurfPos := ⟨": z\n".toList,0⟩
def yRead := (firstEntry 2 ySlot.chars 3).get (by native_decide)
lemma yEnds : (⟨yRead.next,0⟩ : SurfPos) = yEnd := by native_decide
lemma yBlock : SBlockIndented 2 .blockOut ySlot yEnd :=
  yEnds ▸ SBlockIndented_blockIn_to_blockOut yRead.entry
lemma actualOuterColon : ResumeFrames (SLYamlStream start) [.map 2] yEnd :=
  nonemptyPayment _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.zero _))) (.mk _ _) yEnd yBlock

abbrev nextGram : SurfPos := ⟨"\n    : i\n  : y\n: z\n".toList,7⟩
abbrev nextLine : SurfPos := ⟨"    : i\n  : y\n: z\n".toList,0⟩
def nextSc : ScannerState := (stateAt 7).getD (ScannerState.mk' input)
lemma nextReached : (stateAt 7).isSome = true := by native_decide
lemma nextCursor : readCursor nextSc = nextGram := by native_decide
lemma nextMarks : markedCols nextSc = [0,2,4] := by native_decide
lemma nextKey : ∀ e, SSLComments nextGram e → SBlockIndented 4 .blockOut qSlot e := by
  intro e ws
  refine .node 4 .blockOut qSlot e
    (.flowInBlock 5 .blockOut qSlot ⟨'h'::nextGram.chars,6⟩ nextGram e ?_ ?_ ws)
  · exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
  · refine .content _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ ?_ (.nil _)) (.nil _)))
    exact .nonIndicator _ _ _ _
      (by unfold isNsPlainSafe isNsChar; decide) (by decide)
lemma nextOwner : ContentOwnership.At start nextGram nextSc 4 := by
  have old := (source.rewindKey (selected := 4) (by rw [marks]; decide) (by
    intro x hx
    rw [marks] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega) complete).owner
  apply old.returnedQuestion ?_ comments atColumn (.mk _ _) wBlock
    (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.zero _))))) (.mk _ _) nextKey
  apply (MarkedColsIn.self nextSc).mono
  intro x hx
  rw [nextMarks] at hx
  rw [marks]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
  rcases hx with rfl | rfl | rfl <;> simp
lemma nextComments : SSLComments nextGram nextLine :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
lemma nextLineEq : hRead.line = nextLine := by native_decide
lemma nextPayment : ExplValueLine start 2 tailEnd := by
  apply nextOwner.colonAncestorReturn nextComments
    (nextLineEq ▸ hRead.colon.indent) (hRead.colon.literal) 2
    (by rw [nextMarks]; decide) (by decide) tailEnd iBlock tailEnd (.nil _ _)
lemma actualReturnedOuterColon : ResumeFrames (SLYamlStream start) [.map 2] yEnd :=
  nextPayment _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.zero _))) (.mk _ _) yEnd yBlock

#print axioms reached
#print axioms fullScan
#print axioms source
#print axioms paid
#print axioms actualOuterColon
#print axioms nextOwner
#print axioms actualReturnedOuterColon
end QuestionSwitchFixture
