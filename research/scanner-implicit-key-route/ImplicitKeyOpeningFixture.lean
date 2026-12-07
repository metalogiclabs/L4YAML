import InlineKeyRoute
import ImplicitHistoryFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ImplicitKeyOpeningFixture
open ImplicitHistoryFixture
/-- Explicit kernel syntax for the future fixed witness, not a universal
    or execution-derived implicit key producer. -/
lemma futureSequence (n : Nat) : TFlowSequence n .flowOut opening flowGram [] := by
  refine .nonempty _ _ _ _ _ _ _ _ (.mk _ _) (.none _) ?_ (.mk _ _)
  refine .single _ _ _ _ _ _ (.node _ _ _ _ _ (.content _ _ _ _ _ (.plain _ _ _ _ ?_))) (.none _)
  exact .mk _ _ _ _ _ (.mk _ _ _ _
    (.nonIndicator _ _ _ _ (by change isNsPlainSafe .flowIn 'a'; unfold isNsPlainSafe isNsChar; decide) (by decide)) (.nil _)) (.nil _)
lemma route : FlowRoute start opening 1 [] :=
  .of_inline_sequence_key (futureSequence 1) (.mk _ _) (by decide)
lemma openedFound : (scanNextToken afterColon).toOption.join.isSome := by native_decide
def opened := (scanNextToken afterColon).toOption.join.getD seed
lemma openedStep : scanNextToken afterColon = .ok (some opened) := result_default_eq _ openedFound seed
lemma zeroDepths : seed.flowLevel = 0 ∧ afterKey.flowLevel = 0 ∧ afterColon.flowLevel = 0 := by native_decide
lemma beforeS : SDepth0 start afterColon := by
  have initial := scanSeed_depth0 input
  have keyS := initial.2.2.1.step keyStep zeroDepths.1 zeroDepths.2.1 initial.2.2.2
  exact keyS.step colonStep zeroDepths.2.1 zeroDepths.2.2 (initial.2.2.2.step keyStep)
lemma actualOpen : FlowAt start opening 1 [] opened := by
  have positive : 1 ≤ opened.flowLevel := by native_decide
  have clear : afterColon.directivesPresent = false := by native_decide
  have floor : 1 ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf opened := by native_decide
  exact FlowAt.open_from_route openedStep zeroDepths.2.2 positive openWalk openCorr openEvents
    beforeS clear (((scanSeed_depth0 input).2.2.2.step keyStep).step colonStep)
    afterColonState.stream rfl route floor
/-- A real accepted under-run opens with actual syntax/coupling and the
    same original nonempty-entry source. The future fixed sequence is
    written explicitly in the proof; no general opening closure is claimed. -/
lemma underRunOpeningProduced : OpenUnderRun start afterColon openPrep '[' ∧
    MapSource start opening afterColon mapRow ∧ RunReceipt fullTokens afterColon ∧
    FlowAt start opening 1 [] opened :=
  ⟨actualUnderRun,advancedSourceS,acceptedFuture,actualOpen⟩
end ImplicitKeyOpeningFixture
