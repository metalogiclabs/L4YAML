import FrozenRootQuestion
import TracePrefixFixture
import OwnerMapPrefixFixture
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.StreamAccum OwnerSource
namespace FrozenRootQuestionFixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
abbrev eof : SurfPos := ⟨[],0⟩
abbrev bGram : SurfPos := ⟨['\n'],3⟩
abbrev value : SurfPos := ⟨' '::'b'::bGram.chars,1⟩
abbrev colon : SurfPos := ⟨':'::value.chars,0⟩
abbrev gram : SurfPos := ⟨'\n'::colon.chars,5⟩
abbrev right : SurfPos := ⟨']'::gram.chars,4⟩
abbrev inside : SurfPos := ⟨'a'::right.chars,3⟩
abbrev opening : SurfPos := ⟨'['::inside.chars,2⟩
abbrev slot : SurfPos := ⟨' '::opening.chars,1⟩
abbrev start : SurfPos := ⟨'?'::slot.chars,0⟩
abbrev input := String.ofList start.chars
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
def active : ScannerState := if prepared.allowDirectives then
  {prepared with allowDirectives := false,documentEverStarted := true} else prepared
lemma candidate : isKeyCandidate active = true := by native_decide
lemma questionFound : (scanNextToken seed).toOption.join.isSome := by native_decide
def question := (scanNextToken seed).toOption.join.get questionFound
lemma questionStep : scanNextToken seed = .ok (some question) := TracePrefixRuntimeFixture.result_get_eq _ _
lemma produced : RootQuestionProduced start question := seed_question_sources_of_next input prepEq candidate questionStep
lemma atSlot : TracePrefixRuntimeFixture.cursor question = slot := by native_decide
lemma openedFound : (scanNextToken question).toOption.join.isSome := by native_decide
def opened := (scanNextToken question).toOption.join.get openedFound
lemma openedStep : scanNextToken question = .ok (some opened) := TracePrefixRuntimeFixture.result_get_eq _ _
lemma arraysAtOpen : opened.indents = question.indents ∧ opened.pendingKeys = question.pendingKeys := by native_decide
lemma openFlow : opened.inFlow = true := by native_decide
lemma middleFound : (scanNextToken opened).toOption.join.isSome := by native_decide
def middle := (scanNextToken opened).toOption.join.get middleFound
lemma middleStep : scanNextToken opened = .ok (some middle) := TracePrefixRuntimeFixture.result_get_eq _ _
lemma middleFlow : middle.inFlow = true := by native_decide
lemma closeFound : (scanNextToken middle).toOption.join.isSome := by native_decide
def closed := (scanNextToken middle).toOption.join.get closeFound
lemma closeStep : scanNextToken middle = .ok (some closed) := TracePrefixRuntimeFixture.result_get_eq _ _
lemma closeFlow : closed.inFlow = false := by native_decide
lemma accepted : (scan input).isOk = true ∧ (L4YAML.TokenParser.parseYaml input).isOk = true := by native_decide

/-- Only operational array equality is observed at the opening; the
    semantic source and own slot are produced by the new full-step factory. -/
lemma frozenClosed : ∃ q, FrozenRootQuestion start q slot closed := by
  obtain ⟨q,oldSlot,corr,frozen⟩ := FrozenRootQuestion.of_produced produced
  have same : oldSlot = slot := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans atSlot
  subst oldSlot
  exact ⟨q,((frozen.transport arraysAtOpen.1 arraysAtOpen.2).flow_step openFlow middleStep).flow_step middleFlow closeStep⟩

lemma plain : SNsPlain 1 .flowIn inside right :=
  .mk _ _ _ _ _ (.mk _ _ _ _ (.nonIndicator _ _ _ _
    (by unfold isNsPlainSafe isNsChar; decide) (by decide)) (.nil _)) (.nil _)
lemma sequence : SFlowSequence 1 .flowOut opening gram :=
  .nonempty _ _ _ _ _ _ _ (.mk _ _) (.none _)
    (.single _ _ _ _ _ (.node _ _ _ _ (.content _ _ _ _ (.plain _ _ _ _ plain))) (.none _)) (.mk _ _)
lemma traceSequence : TFlowSequence 1 .flowOut opening gram [] :=
  .nonempty _ _ _ _ _ _ _ _ (.mk _ _) (.none _)
    (.single _ _ _ _ _ _ (.node _ _ _ _ _ (.content _ _ _ _ _ (.plain _ _ _ _ plain))) (.none _)) (.mk _ _)
lemma keyBody (e : SurfPos) (comments : SSLComments gram e) : SBlockIndented 0 .blockOut slot e :=
  .node _ _ _ _ (.flowInBlock _ _ _ _ _ _ (TracePrefixFixture.separated 1 _ _)
    (.content _ _ _ _ (.flowSeq _ _ _ _ sequence)) comments)
lemma traceKeyBody (e : SurfPos) (comments : SSLComments gram e) : TBlockIndented 0 .blockOut slot e [] :=
  .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ (TracePrefixFixture.separated 1 _ _)
    (.content _ _ _ _ _ (.flowSeq _ _ _ _ _ traceSequence)) comments)
lemma valueBody : SBlockIndented 0 .blockOut value eof :=
  OwnerMapPrefixFixture.plainBlock 0 'b' _ _ (by unfold isNsPlainSafe isNsChar; decide)
    (by decide) _ (TracePrefixFixture.comments _ _)
lemma traceValueBody : TBlockIndented 0 .blockOut value eof [] :=
  .node _ _ _ _ _ (.flowInBlock _ _ _ _ _ _ _ (TracePrefixFixture.separated 1 _ _)
    (.content _ _ _ _ _ (TracePrefixFixture.plainAt 1 'b' _ _
      (by unfold isNsPlainSafe isNsChar; decide) (by decide))) (TracePrefixFixture.comments _ _))

lemma retainedSlotPays : SLYamlStream start eof := by
  obtain ⟨q,_,level,_,column,lit,kind,marked,_,parent,_⟩ := frozenClosed
  have qCol : q.col = 0 := by have h := glit_col lit; change 1 = q.col+1 at h; omega
  have widths : width closed level = 0 := column.symm.trans qCol
  have fill : Fill closed level slot colon := by
    simpa only [Fill,kind,Bool.false_eq_true,↓reduceIte,widths] using keyBody colon (TracePrefixFixture.comments _ _)
  have payment := parent.resume colon fill (width closed level) marked (Nat.le_refl _)
  rw [widths] at payment
  exact (payment _ _ (.zero _) (.mk _ _) _ valueBody).close

lemma retainedOwnerPays : SLYamlStream start eof := by
  obtain ⟨q,frozen⟩ := frozenClosed
  obtain ⟨level,lit,column,ownerFromKey⟩ := frozen.key_owner
  have qCol : q.col = 0 := by have h := glit_col lit; change 1 = q.col+1 at h; omega
  have widths : width closed level = 0 := column.symm.trans qCol
  obtain ⟨oldQ,oldSlot,oldToken,key,complete,_⟩ := ownerFromKey gram
    (by intro e comments; simpa only [widths] using keyBody e comments)
  exact complete eof (.explicit _ _ _ _ _ _ _ oldToken
    (key colon (TracePrefixFixture.comments _ _)) (by simpa only [widths] using SIndent.zero colon)
    (.mk _ _) (by simpa only [widths] using valueBody)) eof (.nil _ _)

lemma retainedTracePays : TLYamlStream start eof [] := by
  obtain ⟨q,_,level,_,column,lit,_,_,_,_,trace,_⟩ := frozenClosed
  have qCol : q.col = 0 := by have h := glit_col lit; change 1 = q.col+1 at h; omega
  have widths : width closed level = 0 := column.symm.trans qCol
  apply trace eof []
  rw [widths]
  exact .mk _ _ _ _ _ _ (.explicit _ _ _ _ _ _ _ _ _ lit
    (traceKeyBody colon (TracePrefixFixture.comments _ _)) (.zero _) (.mk _ _) traceValueBody) (.nil _ _)

#print axioms frozenClosed
#print axioms retainedSlotPays
#print axioms retainedOwnerPays
#print axioms retainedTracePays
end FrozenRootQuestionFixture
