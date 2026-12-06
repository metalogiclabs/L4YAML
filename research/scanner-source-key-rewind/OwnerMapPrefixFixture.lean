import OwnerMapPrefix
import RunReceiptAdversarial
import TracePrefixRuntimeFixture
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.NodeProduction
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace OwnerMapPrefixFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
abbrev eof : SurfPos := ⟨[],0⟩
abbrev zGram : SurfPos := ⟨['\n'],3⟩
abbrev zSlot : SurfPos := ⟨' '::'z'::zGram.chars,1⟩
abbrev zColon : SurfPos := ⟨':'::zSlot.chars,0⟩
abbrev yGram : SurfPos := ⟨'\n'::zColon.chars,5⟩
abbrev ySlot : SurfPos := ⟨' '::'y'::yGram.chars,3⟩
abbrev yColon : SurfPos := ⟨':'::ySlot.chars,2⟩
abbrev tailEnd : SurfPos := ⟨' '::' '::yColon.chars,0⟩
abbrev iGram : SurfPos := ⟨'\n'::tailEnd.chars,7⟩
abbrev iSlot : SurfPos := ⟨' '::'i'::iGram.chars,5⟩
abbrev hColon : SurfPos := ⟨':'::iSlot.chars,4⟩
abbrev hLine : SurfPos := ⟨' '::' '::' '::' '::hColon.chars,0⟩
abbrev hGram : SurfPos := ⟨'\n'::hLine.chars,7⟩
abbrev qSlot : SurfPos := ⟨' '::'h'::hGram.chars,5⟩
abbrev q : SurfPos := ⟨'?'::qSlot.chars,4⟩
abbrev qLine : SurfPos := ⟨' '::' '::' '::' '::q.chars,0⟩
abbrev wGram : SurfPos := ⟨'\n'::qLine.chars,7⟩
abbrev value : SurfPos := ⟨' '::'w'::wGram.chars,5⟩
abbrev colon : SurfPos := ⟨':'::value.chars,4⟩
abbrev line : SurfPos := ⟨' '::' '::' '::' '::colon.chars,0⟩
abbrev inner : SurfPos := ⟨'\n'::line.chars,5⟩
abbrev oldQ : SurfPos := ⟨'?'::inner.chars,4⟩
abbrev middle : SurfPos := ⟨' '::oldQ.chars,3⟩
abbrev secondQ : SurfPos := ⟨'?'::middle.chars,2⟩
abbrev first : SurfPos := ⟨' '::secondQ.chars,1⟩
abbrev start : SurfPos := ⟨'?'::first.chars,0⟩
abbrev input := String.ofList start.chars

lemma comments (cs : List Char) (col : Nat) : SSLComments ⟨'\n'::cs,col⟩ ⟨cs,0⟩ :=
  .withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)
lemma four (cs : List Char) : SIndent 4 ⟨' '::' '::' '::' '::cs,0⟩ ⟨cs,4⟩ :=
  .succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.succ _ _ _ _ (.zero _))))
lemma plainBlock (n : Nat) (ch : Char) (rest : List Char) (col : Nat)
    (safe : isNsPlainSafe .flowOut ch) (nonIndicator : ¬isIndicatorProp ch)
    (e : SurfPos) (ws : SSLComments ⟨rest,col+2⟩ e) :
    SBlockIndented n .blockOut ⟨' '::ch::rest,col⟩ e := by
  refine .node n .blockOut _ e (.flowInBlock (n+1) .blockOut _ ⟨ch::rest,col+1⟩ ⟨rest,col+2⟩ e ?_ ?_ ws)
  · exact .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _)))
  · refine .content _ _ _ _ (.plain _ _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ ?_ (.nil _)) (.nil _)))
    exact .nonIndicator _ _ _ _ safe nonIndicator
lemma wBlock : SBlockIndented 4 .blockOut value qLine :=
  plainBlock 4 'w' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) _ (comments _ _)
lemma hKey : SBlockIndented 4 .blockOut qSlot hLine :=
  plainBlock 4 'h' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) _ (comments _ _)
lemma keyComplete (e) (ws : SSLComments hGram e) : SBlockIndented 4 .blockOut qSlot e :=
  plainBlock 4 'h' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) e ws
lemma iComplete (e) (ws : SSLComments iGram e) : SBlockIndented 4 .blockOut iSlot e :=
  plainBlock 4 'i' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) e ws

lemma reached : (prefixAt input 7).isSome := by native_decide
def state : ScannerState := (prefixAt input 7).get reached
lemma rows : 3 < state.indents.size := by native_decide
def root : Fin state.indents.size := ⟨1,by have := rows; omega⟩
def parent : Fin state.indents.size := ⟨2,by have := rows; omega⟩
def child : Fin state.indents.size := ⟨3,rows⟩
lemma widths : width state root = 0 ∧ width state parent = 2 ∧ width state child = 4 := by native_decide
lemma rootMapping : state.indents[root].isSequence = false := by native_decide
lemma parentMapping : state.indents[parent].isSequence = false := by native_decide
lemma childMapping : state.indents[child].isSequence = false := by native_decide
lemma nonnegative : 0 ≤ state.indents[root].column := by native_decide
lemma marks : L4YAML.Proofs.RegisterWitness.markedCols state = [0,2,4] := by native_decide
lemma cursor : TracePrefixRuntimeFixture.cursor state = hGram := by native_decide
lemma accepts : (scan input).isOk = true := by native_decide

lemma rootSlot : ParentSlot start first state root :=
  root_question nonnegative rootMapping (by intro c _ h; rw [widths.1] at h ⊢; omega)
    rfl (by simpa only [widths.1] using SIndent.zero start) (.mk _ _)
lemma parentSlot : ParentSlot start middle state parent := by
  apply throughMapPrefixQuestion rootSlot
    (first := secondQ) (question := secondQ)
    (.compact (offset := 1) (by rw [widths.1,widths.2.1]) (.succ _ _ _ _ (.zero _))) parentMapping
  · intro c mark below
    rw [marks] at mark
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mark
    rw [widths.2.1] at below
    rw [widths.1]
    rcases mark with rfl | rfl | rfl <;> omega
  · exact .nil _
  · exact .mk _ _
lemma opening : MapOpening state parent child middle oldQ :=
  .compact (offset := 1) (by rw [widths.2.1,widths.2.2]) (.succ _ _ _ _ (.zero _))
lemma history : MapPrefix state child oldQ q := by
  rw [MapPrefix,widths.2.2]
  exact .cons _ _ _ (.mk _ _ _
    (.explicit _ _ _ _ _ _ _ (.mk _ _) (.empty _ _ _ _ (comments _ _)) (four _) (.mk _ _) wBlock)
    (four _)) (.nil _)
lemma returnedSlot : ParentSlot start qSlot state child := by
  apply throughMapPrefixQuestion parentSlot opening childMapping ?_ history (.mk _ _)
  intro c mark below
  rw [marks] at mark
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mark
  rw [widths.2.2] at below
  rw [widths.2.1]
  rcases mark with rfl | rfl | rfl <;> omega
lemma allOwnersAtH : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols state, Owner start hGram state c := by
  apply returnedSlot.owners
  · intro c mark
    rw [marks] at mark
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mark
    rw [widths.2.2]
    rcases mark with rfl | rfl | rfl <;> omega
  · intro e ws
    simpa only [Fill,childMapping,Bool.false_eq_true,↓reduceIte,widths.2.2] using keyComplete e ws

lemma iReached : (prefixAt input 9).isSome := by native_decide
def afterI : ScannerState := (prefixAt input 9).get iReached
lemma iRows : 3 < afterI.indents.size := by native_decide
def parentI : Fin afterI.indents.size := ⟨2,by have := iRows; omega⟩
def childI : Fin afterI.indents.size := ⟨3,iRows⟩
lemma iWidths : width afterI parentI = 2 ∧ width afterI childI = 4 := by native_decide
lemma iMapping : afterI.indents[childI].isSequence = false := by native_decide
lemma iMarks : L4YAML.Proofs.RegisterWitness.markedCols afterI = [0,2] := by native_decide
lemma iCursor : TracePrefixRuntimeFixture.cursor afterI = iGram := by native_decide
lemma sameParent : afterI.indents[parentI] = state.indents[parent] := by native_decide
lemma parentAtI : ParentSlot start middle afterI parentI := by
  apply parentSlot.reindex sameParent
  intro c mark _
  rw [iMarks] at mark
  rw [marks]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mark ⊢
  exact mark.elim Or.inl (fun h => Or.inr (Or.inl h))
lemma openingI : MapOpening afterI parentI childI middle oldQ :=
  .compact (offset := 1) (by rw [iWidths.1,iWidths.2]) (.succ _ _ _ _ (.zero _))
lemma historyI : MapPrefix afterI childI oldQ q := by
  simpa only [MapPrefix,iWidths.2,widths.2.2] using history
lemma valueSlot : ParentSlot start iSlot afterI childI := by
  apply throughMapPrefixValue parentAtI openingI iMapping ?_ historyI (.mk _ _) (keyEnd := hLine)
    (by simpa only [iWidths.2] using hKey) (by simpa only [iWidths.2] using four hColon.chars) (.mk _ _)
  intro c mark _
  rw [iMarks] at mark
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mark
  rw [iWidths.1]
  rcases mark with rfl | rfl <;> omega
lemma allOwnersAfterI : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols afterI, Owner start iGram afterI c := by
  apply valueSlot.owners
  · intro c mark
    rw [iMarks] at mark
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mark
    rw [iWidths.2]
    rcases mark with rfl | rfl <;> omega
  · intro e ws
    simpa only [Fill,iMapping,Bool.false_eq_true,↓reduceIte,iWidths.2] using iComplete e ws

lemma yBlock : SBlockIndented 2 .blockOut ySlot zColon :=
  plainBlock 2 'y' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) _ (comments _ _)
lemma zBlock : SBlockIndented 0 .blockOut zSlot eof :=
  plainBlock 0 'z' _ _ (by unfold isNsPlainSafe isNsChar; decide) (by decide) _ (comments _ _)
lemma outerRoute : ExplValueLine start 0 zColon :=
  (allOwnersAfterI 2 (by rw [iMarks]; decide)).colonAncestorReturn (comments _ _)
    (.succ _ _ _ _ (.succ _ _ _ _ (.zero _))) (.mk _ _) 0 (by rw [iMarks]; decide) (by decide)
    zColon yBlock zColon (.nil _ _)
lemma grammar : SLYamlStream start eof :=
  (outerRoute _ _ (.zero _) (.mk _ _) eof zBlock).close

#print axioms allOwnersAtH
#print axioms allOwnersAfterI
#print axioms grammar
end OwnerMapPrefixFixture
