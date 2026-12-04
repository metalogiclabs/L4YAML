import L4YAML.Parser.State
open L4YAML L4YAML.TokenParser
namespace TagResolverCollision
set_option maxHeartbeats 200000
set_option maxRecDepth 2048

def handles : Array (String × String) := #[("!e!", "!!")]

theorem storedCollision : resolveTag handles "!!" "int" = resolveTag handles "!e!" "int" := by
  simp [resolveTag, handles]

theorem semanticDistinction : ("tag:yaml.org,2002:int" : String) ≠ "!!int" := by
  decide

/-- A consumer of the resolved string alone cannot preserve both meanings. -/
theorem noFaithfulStringConsumer :
    ¬ ∃ f : String → String,
      f (resolveTag handles "!!" "int") = "tag:yaml.org,2002:int" ∧
      f (resolveTag handles "!e!" "int") = "!!int" := by
  rintro ⟨f, standard, locallyRebound⟩
  rw [storedCollision] at standard
  exact semanticDistinction (standard.symm.trans locallyRebound)

#print axioms storedCollision
#print axioms semanticDistinction
#print axioms noFaithfulStringConsumer
end TagResolverCollision
