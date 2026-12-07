import QuestionHistoryNestedFixture
import PrefixedValuePack
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.RegisterWitness
open L4YAML.Proofs.NodeProduction
open L4YAML.Proofs.IndentStackCover
set_option autoImplicit false
namespace QuestionHistoryValuePackFixture
open QuestionHistoryNestedFixture

/- The actual produced phase supplies every current marked column's
   complete strict payload at the original closing cursor, not merely
   the later column-0 EOF example. -/
lemma currentValuePack : ∃ ns : List Nat, MarkedColsIn closed ns ∧ ∀ nv ∈ ns,
    ∀ line ind value, SSLComments gram line → SIndent nv line ind → GLit ':' ind value →
    ∀ ending, SBlockIndented nv .blockOut value ending →
      ResumeFrames (SLYamlStream start) [FrameLevel.map nv] ending := by
  obtain ⟨_,ending,corr,ns,covered,pack⟩ := phaseMiddle.close_valuePack closedStep closedZero
  have same : ending = gram := (TracePrefixRuntimeFixture.cursor_eq corr).symm.trans closedCursor
  subst ending
  exact ⟨ns,covered,pack⟩

end QuestionHistoryValuePackFixture
