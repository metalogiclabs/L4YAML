import AlignedFlow
import FlowCloseRuntimeControl
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf
open StreamBridge
namespace AlignedFlowFixture
open FrozenRootQuestionFixture (start opened middle closed middleStep closeStep gram)
open FlowCloseRuntimeControl (openedTrace middleDepth closedDepth)
open RightOpeningMetadataFixture (afterDepth)
lemma actualClose : ∃ base floor prior, FlowAt start base floor prior opened ∧
    Depth0 start closed ∧ ClosedFlowAt base prior closed := by
  obtain ⟨base,floor,prior,source⟩ := FlowAt.of_inv openedTrace
  have current := (source.step middleStep afterDepth).1 middleDepth
  have close := (current.step closeStep middleDepth).2 closedDepth
  exact ⟨base,floor,prior,source,close⟩
local instance (a b : SurfPos) : Decidable (a = b) :=
  decidable_of_iff (a.chars = b.chars ∧ a.col = b.col) (by cases a; cases b; simp)
lemma actualCursor : TracePrefixRuntimeFixture.cursor closed = gram := by native_decide
lemma actualContent : ∃ base prior events,
    (∀ n, n ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf closed →
      TFlowContent n .flowOut base gram events) ∧
    L4YAML.Proofs.Serialization.TokenEvents.goOut closed.tokens.toList [] = (prior ++ events,[]) := by
  obtain ⟨base,_,prior,_,_,ending,events,corr,content,coupling⟩ := actualClose
  have same : ending = gram := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans actualCursor
  subst ending
  exact ⟨base,prior,events,content,coupling⟩
#print axioms actualClose
#print axioms actualContent
end AlignedFlowFixture
