import SameRowPhase
import RebuiltNestedFixture
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
set_option maxRecDepth 10000
namespace SameRowExecuted
open RebuiltNestedFixture (result_default_eq)
abbrev input := "?\n? [a]\n: b\n"
abbrev start : SurfPos := ⟨input.toList,0⟩
abbrev seed := scanSeed input
lemma firstFound : (scanNextToken_preprocess seed).toOption.join.isSome := by native_decide
def firstPair := (scanNextToken_preprocess seed).toOption.join.getD (seed,'?')
lemma firstChar : firstPair.2 = '?' := by native_decide
lemma firstWalk : scanNextToken_preprocess seed = .ok (some (firstPair.1,'?')) := by
  have actual := result_default_eq (scanNextToken_preprocess seed) firstFound (seed,'?')
  change scanNextToken_preprocess seed = .ok (some (firstPair.1,firstPair.2)) at actual
  rwa [firstChar] at actual
lemma rootFound : (scanNextToken seed).toOption.join.isSome := by native_decide
def root := (scanNextToken seed).toOption.join.getD seed
lemma rootStep : scanNextToken seed = .ok (some root) := result_default_eq _ rootFound seed
lemma rootFlags : firstPair.1.inFlow = false ∧
    isKeyCandidate (if firstPair.1.allowDirectives then
      {firstPair.1 with allowDirectives := false,documentEverStarted := true} else firstPair.1) = true := by native_decide
lemma rootRaw : scanNextToken_dispatchBlockIndicators
    (if firstPair.1.allowDirectives then
      {firstPair.1 with allowDirectives := false,documentEverStarted := true} else firstPair.1)
    '?' = .ok (some root) := question_dispatch_of_next firstWalk rootFlags.1 rootFlags.2 rootStep
lemma rootPhase : QuestionSourcePairs start [] root := seed_question_phase input firstWalk rootRaw
lemma prepFound : (scanNextToken_preprocess root).toOption.join.isSome := by native_decide
def prepPair := (scanNextToken_preprocess root).toOption.join.getD (seed,'?')
abbrev prep := prepPair.1
lemma prepChar : prepPair.2 = '?' := by native_decide
lemma walk : scanNextToken_preprocess root = .ok (some (prep,'?')) := by
  have actual := result_default_eq (scanNextToken_preprocess root) prepFound (seed,'?')
  change scanNextToken_preprocess root = .ok (some (prep,prepPair.2)) at actual
  rwa [prepChar] at actual
lemma afterFound : (scanNextToken root).toOption.join.isSome := by native_decide
def after := (scanNextToken root).toOption.join.getD seed
lemma step : scanNextToken root = .ok (some after) := result_default_eq _ afterFound seed
lemma flags : prep.inFlow = false ∧
    isKeyCandidate (if prep.allowDirectives then
      {prep with allowDirectives := false,documentEverStarted := true} else prep) = true := by native_decide
lemma raw : scanNextToken_dispatchBlockIndicators
    (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
    '?' = .ok (some after) := question_dispatch_of_next walk flags.1 flags.2 step
lemma same : root.currentIndent = (prep.col : Int) := by native_decide
lemma phase : QuestionSourcePairs start [] after :=
  rootPhase.actual_same_question_phase ((scanSeed_depth0 input).2.2.2.step rootStep) walk flags.1 raw same
lemma accepted : (scan input).isOk = true := by native_decide
lemma current : QuestionSourcePairs start [] after ∧
    L4YAML.Proofs.RegisterWitness.markedCols after = [0] ∧ (scan input).isOk = true :=
  ⟨phase,by native_decide,accepted⟩
end SameRowExecuted
