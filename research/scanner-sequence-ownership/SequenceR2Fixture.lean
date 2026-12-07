import SequenceOriginalSource
import RebuiltOwnerTransport
import TracePrefixRuntimeFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.Serialization.TraceOf OwnerSource StreamBridge
open L4YAML.Proofs.RegisterWitness
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace SequenceR2Fixture
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
lemma result_default_eq {E A : Type} (r : Except E (Option A))
    (h : r.toOption.join.isSome) (fallback : A) :
    r = .ok (some (r.toOption.join.getD fallback)) := by
  cases r with
  | error e => cases h
  | ok value => cases value with
    | none => cases h
    | some a => rfl
lemma ok_of_toOption {E A : Type} {r : Except E A} {a : A}
    (h : r.toOption = some a) : r = .ok a := by
  cases r with
  | error e => cases h
  | ok b => exact congrArg Except.ok (Option.some.inj h)
abbrev ending : SurfPos := ⟨['\n',':',' ','a','\n'],5⟩
abbrev valueStart : SurfPos := ⟨'b'::ending.chars,4⟩
abbrev dashSlot : SurfPos := ⟨' '::valueStart.chars,3⟩
abbrev dashAt : SurfPos := ⟨'-'::dashSlot.chars,2⟩
abbrev rootSlot : SurfPos := ⟨' '::dashAt.chars,1⟩
abbrev start : SurfPos := ⟨'?'::rootSlot.chars,0⟩
abbrev input := String.ofList start.chars
abbrev seed := scanSeed input
lemma rootPrepFound : (scanNextToken_preprocess seed).toOption.join.isSome := by native_decide
def rootPair := (scanNextToken_preprocess seed).toOption.join.getD (seed,'?')
lemma rootChar : rootPair.2 = '?' := by native_decide
lemma rootWalk : scanNextToken_preprocess seed = .ok (some (rootPair.1,'?')) := by
  have actual := result_default_eq (scanNextToken_preprocess seed) rootPrepFound (seed,'?')
  change scanNextToken_preprocess seed = .ok (some (rootPair.1,rootPair.2)) at actual
  rwa [rootChar] at actual
lemma rootFound : (scanNextToken seed).toOption.join.isSome := by native_decide
def root := (scanNextToken seed).toOption.join.getD seed
lemma rootStep : scanNextToken seed = .ok (some root) := result_default_eq _ rootFound seed
lemma candidate : isKeyCandidate (if rootPair.1.allowDirectives then
    {rootPair.1 with allowDirectives := false,documentEverStarted := true} else rootPair.1) = true := by native_decide
lemma rootProduced : RootQuestionProduced start root :=
  seed_question_sources_of_next input rootWalk candidate rootStep
lemma rootCursor : TracePrefixRuntimeFixture.cursor root = rootSlot := by native_decide
lemma dashPrepFound : (scanNextToken_preprocess root).toOption.join.isSome := by native_decide
def dashPair := (scanNextToken_preprocess root).toOption.join.getD (seed,'-')
def dashPrep := dashPair.1
lemma dashChar : dashPair.2 = '-' := by native_decide
lemma dashWalk : scanNextToken_preprocess root = .ok (some (dashPrep,'-')) := by
  have actual := result_default_eq (scanNextToken_preprocess root) dashPrepFound (seed,'-')
  change scanNextToken_preprocess root = .ok (some (dashPrep,dashPair.2)) at actual
  rwa [dashChar] at actual
lemma dashCursor : TracePrefixRuntimeFixture.cursor dashPrep = dashAt := by native_decide
lemma dashFound : (scanNextToken root).toOption.join.isSome := by native_decide
def afterDash := (scanNextToken root).toOption.join.getD seed
lemma dashStep : scanNextToken root = .ok (some afterDash) := result_default_eq _ dashFound seed
lemma dashRaw : scanNextToken_dispatchBlockIndicators dashPrep '-' = .ok (some afterDash) := by
  apply TracePrefixRuntimeFixture.result_eq_of_join
  native_decide
lemma sizes : root.indents.size = 2 ∧ dashPrep.indents.size = 2 ∧ afterDash.indents.size = 3 := by native_decide
def rootRow : Fin root.indents.size := ⟨1,by rw [sizes.1]; decide⟩
def parent : Fin dashPrep.indents.size := ⟨1,by rw [sizes.2.1]; decide⟩
def child : Fin afterDash.indents.size := ⟨2,by rw [sizes.2.2]; decide⟩
lemma dashPrepRows : dashPrep.indents = #[{column := -1,isSequence := false},
    {column := 0,isSequence := false}] := by native_decide
lemma dashRows : afterDash.indents = #[{column := -1,isSequence := false},
    {column := 0,isSequence := false},{column := 2,isSequence := true}] := by native_decide
lemma widthChild : width afterDash child = 2 := by simp [width,dashRows,child]
lemma afterDashCursor : TracePrefixRuntimeFixture.cursor afterDash = dashSlot := by native_decide
lemma dashSource : SeqSlot start dashSlot afterDash child := by
  obtain ⟨frame,family,q,slot,level,top,column,lit,corr,source,original,trace,history,block,state,pending⟩ := rootProduced
  have sameSlot : slot = rootSlot := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans rootCursor
  subst slot
  have sameRow : level = rootRow := Fin.ext (by change level.val = 1; have := sizes.1; omega)
  subst level
  have keyTop : root.explicitKeyCol ≤ root.currentIndent := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,keyAt,_⟩ := frame
    exact Int.le_of_eq keyAt
  have arrays := preprocess_arrays_of_right dashWalk keyTop (by native_decide)
  have row : dashPrep.indents[parent] = root.indents[rootRow] := by simp only [arrays.1]; rfl
  have originalAtDash := original.reindex row (fun c member _ =>
    (preprocess_markedCols dashWalk (MarkedColsIn.self root)).mem member)
  obtain ⟨position,atPosition⟩ := scanNextToken_preprocess_corr root rootSlot corr dashPrep '-' dashWalk
  have atDash : ScannerSurfCorr dashPrep dashAt :=
    ((TracePrefixRuntimeFixture.cursor_eq atPosition).symm.trans dashCursor) ▸ atPosition
  have bundle := (scanSeed_depth0 input).2.2.2.step rootStep
  have sound := L4YAML.Proofs.PendingKeySound.preprocess_sound dashWalk bundle.sound bundle.mono
  have mono := L4YAML.Proofs.IndentStackMono.preprocess_mono dashWalk bundle.mono
  obtain ⟨actualChild,actualSlot,index,rowAfter,token,atSlot,sequence⟩ := originalAtDash.compact_dash
    (by simp [dashPrepRows,parent]) (by change 1 = dashPrep.indents.size-1; rw [sizes.2.1]) mono sound.slots
    atDash (preprocess_some_peek dashWalk) dashRaw (by simp [width,dashPrepRows,parent])
    (show SIndent 1 rootSlot dashAt from .succ _ _ _ _ (.zero _))
  have sameChild : actualChild = child := Fin.ext (by change actualChild.val = 2; rw [index,sizes.2.1])
  subst actualChild
  have same : actualSlot = dashSlot := (TracePrefixRuntimeFixture.cursor_eq atSlot).symm.trans afterDashCursor
  exact same ▸ sequence
lemma dashMarked : 0 ∈ markedCols afterDash := by native_decide
lemma dashBound : ∀ column ∈ markedCols afterDash, column ≤ width afterDash child := by
  exact marked_le_top_row (((scanSeed_depth0 input).2.2.2.step rootStep).step dashStep).mono
    (by change 2 = afterDash.indents.size-1; rw [sizes.2.2])
lemma strictPendingBlock : ∀ nv ∈ markedCols afterDash,
    ∀ mid, SBlockIndented 2 .blockIn dashSlot mid →
    ∀ last, SCompactSeqTail 2 mid last → ExplValueLine start nv last := by
  simpa only [widthChild] using dashSource.pending_block_pack dashBound
lemma strictPendingBlock0 : ∀ mid, SBlockIndented 2 .blockIn dashSlot mid →
    ∀ last, SCompactSeqTail 2 mid last → ExplValueLine start 0 last := strictPendingBlock 0 dashMarked

lemma valuePrepFound : (scanNextToken_preprocess afterDash).toOption.join.isSome := by native_decide
def valuePair := (scanNextToken_preprocess afterDash).toOption.join.getD (seed,'b')
def valuePrep := valuePair.1
lemma valueChar : valuePair.2 = 'b' := by native_decide
lemma valueWalk : scanNextToken_preprocess afterDash = .ok (some (valuePrep,'b')) := by
  have actual := result_default_eq (scanNextToken_preprocess afterDash) valuePrepFound (seed,'b')
  change scanNextToken_preprocess afterDash = .ok (some (valuePrep,valuePair.2)) at actual
  rwa [valueChar] at actual
lemma valueCursor : TracePrefixRuntimeFixture.cursor valuePrep = valueStart := by native_decide
lemma valueFound : (scanNextToken afterDash).toOption.join.isSome := by native_decide
def afterValue := (scanNextToken afterDash).toOption.join.getD seed
lemma valueStep : scanNextToken afterDash = .ok (some afterValue) := result_default_eq _ valueFound seed
lemma valueRaw : scanNextToken_dispatchContent valuePrep 'b' = .ok afterValue := by
  apply ok_of_toOption
  native_decide
lemma valueSizes : valuePrep.indents.size = 3 ∧ afterValue.indents.size = 3 := by native_decide
def prepChild : Fin valuePrep.indents.size := ⟨2,by rw [valueSizes.1]; decide⟩
def valueChild : Fin afterValue.indents.size := ⟨2,by rw [valueSizes.2]; decide⟩
lemma valueRows : afterValue.indents = #[{column := -1,isSequence := false},
    {column := 0,isSequence := false},{column := 2,isSequence := true}] := by native_decide
lemma valueWidth : width afterValue valueChild = 2 := by simp [width,valueRows,valueChild]
lemma sourceAfterValue : SeqSlot start dashSlot afterValue valueChild := by
  have arrays := preprocess_arrays_of_right valueWalk (by native_decide) (by native_decide)
  have row : valuePrep.indents[prepChild] = afterDash.indents[child] := by simp only [arrays.1]; rfl
  have prepSource := dashSource.reindex row (fun _ member _ =>
    (preprocess_markedCols valueWalk (MarkedColsIn.self afterDash)).mem member)
  exact prepSource.content_original valueRaw rfl
lemma valueMarked : 0 ∈ markedCols afterValue := by native_decide
lemma valueBound : ∀ column ∈ markedCols afterValue, column ≤ width afterValue valueChild :=
  marked_le_top_row ((((scanSeed_depth0 input).2.2.2.step rootStep).step dashStep).step valueStep).mono
    (by change 2 = afterValue.indents.size-1; rw [valueSizes.2])
lemma strictPendingContent : ∃ gram scan,
    ScannerSurfCorr afterValue scan ∧ GStar SSWhite gram scan ∧
    (∀ nv ∈ markedCols afterValue, ∀ mid, SSLComments gram mid →
      ∀ last, SCompactSeqTail 2 mid last → ExplValueLine start nv last) ∧
    (∀ mid, SSLComments gram mid → ∀ last, SCompactSeqTail 2 mid last → ExplValueLine start 0 last) := by
  obtain ⟨position,atPosition⟩ := scanNextToken_preprocess_corr afterDash dashSlot
    (by obtain ⟨_,_,_,slot,_,_,_,_,corr,_⟩ := rootProduced
        have rootCorr : ScannerSurfCorr root rootSlot := ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans rootCursor) ▸ corr
        obtain ⟨sp,corrDash⟩ := scanNextToken_corr root rootSlot rootCorr afterDash dashStep
        exact ((TracePrefixRuntimeFixture.cursor_eq corrDash).symm.trans afterDashCursor) ▸ corrDash)
    valuePrep 'b' valueWalk
  have atValue : ScannerSurfCorr valuePrep valueStart :=
    ((TracePrefixRuntimeFixture.cursor_eq atPosition).symm.trans valueCursor) ▸ atPosition
  obtain ⟨gram,scan,content,whites,corr⟩ := ContentBridge.content_leaf_at 3 atValue
    (preprocess_some_peek valueWalk) (by native_decide) (by native_decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) valueRaw (by native_decide)
  have item : ∀ mid, SSLComments gram mid → SBlockIndented 2 .blockIn dashSlot mid := by
    intro mid comments
    exact .node _ _ _ _ (.flowInBlock _ _ _ _ _ _
      (TracePrefixFixture.separated 3 _ _) (.content _ _ _ _ content.to_surface) comments)
  have pack := sourceAfterValue.pending_content_pack valueBound (by simpa only [valueWidth] using item)
  have exactPack : ∀ nv ∈ markedCols afterValue, ∀ mid, SSLComments gram mid →
      ∀ last, SCompactSeqTail 2 mid last → ExplValueLine start nv last := by
    simpa only [valueWidth] using pack
  exact ⟨gram,scan,corr,whites,exactPack,exactPack 0 valueMarked⟩
end SequenceR2Fixture
