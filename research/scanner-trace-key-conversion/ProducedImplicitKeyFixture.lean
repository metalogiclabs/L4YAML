import ClosedFlowImplicitKey
import ExecutedKeyOpeningFixture
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.SurfaceSpan L4YAML.CharPredicates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ProducedImplicitKeyFixture
open ImplicitHistoryFixture
lemma noBreak : ¬ BreakBetween opening flowGram := by
  rintro ⟨pre,span,ch,member,crossed⟩
  have equation : ['[','a',']'] ++ flowGram.chars = pre ++ flowGram.chars := span
  have same : pre = ['[','a',']'] := (List.append_cancel_right equation).symm
  subst pre
  simp only [List.mem_cons] at member
  rcases member with rfl | rfl | rfl | impossible
  · exact (by decide : ¬ isLineBreakProp '[') crossed
  · exact (by decide : ¬ isLineBreakProp 'a') crossed
  · exact (by decide : ¬ isLineBreakProp ']') crossed
  · cases impossible

/-- This implicit key comes from actual accepted future flow execution,
    re-read through the generic event-preserving conversion. There is no
    written future collection/key or new source assumption. -/
lemma actualKey : ∃ events, TImplicitKey opening flowGram events ∧
    L4YAML.Proofs.Serialization.TokenEvents.goOut ExecutedKeyOpeningFixture.closed.tokens.toList [] = (events,[]) := by
  obtain ⟨value,token⟩ := ExecutedKeyOpeningFixture.producedDelimiter
  simpa only [List.nil_append] using
    ExecutedKeyOpeningFixture.producedClosed.implicit_key_from_span
      ExecutedKeyOpeningFixture.closedCorr (GOpt.none _) token noBreak
end ProducedImplicitKeyFixture
