import Tests.Guards.Proofs.RootBlockIndent

/- #656 at b5f05e576c6977ce9b3f3becbb1d78613058e9bf has the same
TLYamlStream as #674. Retain the exact right hand side of its TraceOf. -/
namespace L4YAML.Proofs.Serialization.TraceOf.Rebased
open L4YAML.Proofs.Serialization.SerializationWellFormed
open RootTab

def Trace656 (input : String) (ev : List Event) : Prop :=
  RootBlockIndent input ∧ ∃ col, TLYamlStream ⟨input.toList, 0⟩ ⟨[], col⟩ ev

lemma equal : Trace656 = TraceOf :=
  funext fun i => funext fun ev => propext (redundant i ev).symm

lemma sameWellFormed (i : String) :
    (∀ ev, Trace656 i ev → SerializationWellFormed ev) ↔ TraceWellFormed i := by
  rw [equal]
  exact Iff.rfl

#print axioms equal
#print axioms sameWellFormed
end L4YAML.Proofs.Serialization.TraceOf.Rebased
