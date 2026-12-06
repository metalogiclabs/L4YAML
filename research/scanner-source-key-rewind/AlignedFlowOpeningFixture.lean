import AlignedFlowFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open StreamBridge
namespace AlignedFlowOpeningFixture
open FrozenRootQuestionFixture (start question opened middle closed slot opening gram produced atSlot openedStep middleStep closeStep)
open FlowCloseRuntimeControl (middleDepth closedDepth openingFacts)
open RightOpeningMetadataFixture (prepared character walk beforeDepth afterDepth)
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
lemma beforeCorr : ScannerSurfCorr question slot := by
  obtain ⟨_,_,_,oldSlot,_,_,_,_,corr,_⟩ := produced
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans atSlot) ▸ corr
lemma openingCursor : TracePrefixRuntimeFixture.cursor prepared = opening := by native_decide
lemma openingCorr : ScannerSurfCorr prepared opening := by
  obtain ⟨p,corr⟩ := scanNextToken_preprocess_corr question slot beforeCorr prepared character walk
  exact ((TracePrefixRuntimeFixture.cursor_eq corr).symm.trans openingCursor) ▸ corr
lemma emptyBefore : goOut question.tokens.toList [] = ([],[]) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,state,_⟩ := produced
  simpa using state.events
lemma emptyPrepared : goOut prepared.tokens.toList [] = ([],[]) :=
  (preprocess_goOut walk).trans emptyBefore
lemma sourceOpen : ∃ m, FlowAt start opening m [] opened :=
  FlowAt.open_of_facts openedStep beforeDepth afterDepth walk openingCorr emptyPrepared openingFacts
lemma sourceClosed : Depth0 start closed ∧ ClosedFlowAt opening [] closed := by
  obtain ⟨m,source⟩ := sourceOpen
  have stepped := (source.step middleStep afterDepth).1 middleDepth
  exact (stepped.step closeStep middleDepth).2 closedDepth
lemma emptyClosed : goOut closed.tokens.toList [] = ([],[]) := by native_decide
lemma actualContent : ∀ n, n ≤ minContentIndentOf closed → TFlowContent n .flowOut opening gram [] := by
  obtain ⟨ending,events,corr,content,coupling⟩ := sourceClosed.2
  have position : ending = gram :=
    (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans AlignedFlowFixture.actualCursor
  subst ending
  have noEvents : events = [] := by
    exact (Prod.mk.inj (by simpa only [List.nil_append] using coupling.symm.trans emptyClosed)).1
  subst events
  exact content
lemma currentFloor : 1 ≤ minContentIndentOf closed := by
  obtain ⟨_,_,level,_,_,_,_,_,source,_⟩ := RightOpeningMetadataFixture.frozenClosed
  have bundle := sourceClosed.1.2.2
  have lower := row_le_top bundle.mono bundle.base level
  have nonnegative := source.nonnegative
  unfold minContentIndentOf
  omega
lemma actualKey (e : SurfPos) (comments : SSLComments gram e) : TBlockIndented 0 .blockOut slot e [] := by
  obtain ⟨ending,events,corr,key,coupling⟩ := sourceClosed.2.key_completion
    (TracePrefixFixture.separated 1 _ _) currentFloor
  have position : ending = gram :=
    (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans AlignedFlowFixture.actualCursor
  subst ending
  have noEvents : events = [] := by
    exact (Prod.mk.inj (by simpa only [List.nil_append] using coupling.symm.trans emptyClosed)).1
  subst events
  exact key e comments
#print axioms sourceOpen
#print axioms sourceClosed
#print axioms actualContent
#print axioms actualKey
end AlignedFlowOpeningFixture
