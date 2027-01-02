import Tests.Guards.Proofs.Section77
import Repair
open L4YAML L4YAML.TokenParser EntryOrder
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Tests.Guards.Section77
namespace SourceBoundary

def Language (x : String) : Prop := ExactSurfaceLanguage x ∧ TraceWellFormed x
lemma membership (m : Bool) (n k : Fin 3) : Language (text m n k) := by
  have h := accepted m n k
  apply (parse_iff_grammar _).mp
  cases he : parseYaml (text m n k) with
  | error e => rw [he] at h; contradiction
  | ok d => exact ⟨d,rfl⟩

abbrev Reading := String → Array YamlDocument → Prop
/-- An independent source semantics must cover this acyclic production.
Only the second item's outer kind is required. -/
def Adequate (R : Reading) : Prop :=
  ∀ m n k, ∃ d, R (text m n k) d ∧
    last (fun _ => .ok d) (text m n k) = some (expect m n k)

def Correct (R : Reading) (p : Reader) : Prop :=
  ∀ s, Language s → ∀ d, R s d → p s = .ok d

lemma impossible (R : Reading) (hR : Adequate R) : ¬ Correct R parseYaml := by
  intro h
  apply refuted
  intro m n k
  obtain ⟨d,hd,hk⟩ := hR m n k
  unfold last at hk ⊢
  rw [h _ (membership m n k) d hd]
  exact hk

/-- Source syntax defines documents before any execution. -/
def fragment (x : String) (ds : Array YamlDocument) :=
  ∃ m n k, x = text m n k ∧ ds = expected m n k
lemma adequate : Adequate fragment := by
  intro m n k
  refine ⟨expected m n k, ⟨m,n,k,rfl,rfl⟩, ?_⟩
  exact (by native_decide : ∀ (p : Bool) (q r : Fin 3),
    last (fun _ => .ok (expected p q r)) (text p q r) = some (expect p q r)) m n k

lemma actual_failure : ¬ Correct fragment parseYaml := impossible fragment adequate
#print axioms membership
#print axioms impossible
#print axioms actual_failure
end SourceBoundary
