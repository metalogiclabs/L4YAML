import MapQuestionFrame
import TracePrefixRuntimeFixture
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open TracePrefixFixture TracePrefixRuntimeFixture
namespace MapQuestionFrameFixture

lemma stateAt_bundle {n : Nat} {state : ScannerState}
    (atState : stateAt n = some state) : StreamBridge.ScanBundle state := by
  induction n generalizing state with
  | zero =>
    simp only [stateAt,Option.some.injEq] at atState
    exact atState ▸ (StreamBridge.scanSeed_depth0 input).2.2.2
  | succ n ih =>
    obtain ⟨old,atOld,step⟩ := stateAt_succ atState
    exact (ih atOld).step step

lemma prepared_slots : L4YAML.Proofs.PendingKeySound.SlotsOk prepared :=
  (L4YAML.Proofs.PendingKeySound.preprocess_sound prepEq
    (stateAt_bundle before_at).sound (stateAt_bundle before_at).mono).slots
lemma prepared_base : L4YAML.Proofs.IndentStackBase.SentinelBase prepared :=
  L4YAML.Proofs.IndentStackBase.preprocess_base prepEq (stateAt_bundle before_at).base
lemma top : prepared.currentIndent ≤ (prepared.col : Int) := by native_decide

lemma frame : MapQuestionFrame start after :=
  mapQuestionFrame_of_step actualState prepared_corr peek noflow prepared_slots prepared_base top
    dispatch (prior := []) (fun e ev body => originalMap e ev body) history rfl floor next

#print axioms mapQuestionFrame_of_step
#print axioms frame
end MapQuestionFrameFixture
