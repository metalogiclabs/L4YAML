import OwnerRowGeometry
import OwnerMapPrefixFixture
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open OwnerSource OwnerMapPrefixFixture
namespace OwnerRowGeometryFixture

lemma prefix_succ {source : String} {n : Nat} {state : ScannerState}
    (atState : prefixAt source (n+1) = some state) :
    ∃ before, prefixAt source n = some before ∧ scanNextToken before = .ok (some state) := by
  rw [prefixAt] at atState
  cases old : prefixAt source n with
  | none => simp [old] at atState
  | some before =>
    rw [old] at atState
    exact ⟨before,rfl,TracePrefixRuntimeFixture.result_eq_of_join _ _ atState⟩

lemma prefix_bundle {source : String} {n : Nat} {state : ScannerState}
    (atState : prefixAt source n = some state) : StreamBridge.ScanBundle state := by
  induction n generalizing state with
  | zero =>
    simp only [prefixAt,Option.some.injEq] at atState
    exact atState ▸ (StreamBridge.scanSeed_depth0 source).2.2.2
  | succ n ih =>
    obtain ⟨before,atBefore,step⟩ := prefix_succ atState
    exact (ih atBefore).step step

lemma monoH : L4YAML.Proofs.IndentStackMono.Mono state :=
  (prefix_bundle (TracePrefixRuntimeFixture.option_get_eq (prefixAt input 7) reached)).mono
lemma monoI : L4YAML.Proofs.IndentStackMono.Mono afterI :=
  (prefix_bundle (TracePrefixRuntimeFixture.option_get_eq (prefixAt input 9) iReached)).mono

lemma questionDomain : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols state,
    c < width state child → c ≤ width state parent := adjacent_ancestors monoH rfl
lemma ownConsumed : width afterI childI ∉ L4YAML.Proofs.RegisterWitness.markedCols afterI := by
  rw [iWidths.2,iMarks]
  decide
lemma valueDomain : ∀ c ∈ L4YAML.Proofs.RegisterWitness.markedCols afterI,
    c ≤ width afterI childI → c ≤ width afterI parentI :=
  adjacent_value_ancestors monoI rfl ownConsumed

#print axioms questionDomain
#print axioms valueDomain
end OwnerRowGeometryFixture
