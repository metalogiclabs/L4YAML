import DirectSection77
open L4YAML L4YAML.TokenParser L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Tests.Guards

-- State both quantifiers independently of ExactSurfaceLanguage, TraceWellFormed and Section77.
def accepts (i : String) : Prop := ∃ docs, parseYaml i = .ok docs
def derives (i : String) (ev : List Event) : Prop :=
  ∃ col, TLYamlStream ⟨i.toList, 0⟩ ⟨[], col⟩ ev
def valid (i : String) : Prop :=
  (∃ ev, derives i ev) ∧ ∀ ev, derives i ev → SerializationWellFormed ev

lemma expanded (i : String) : accepts i ↔ valid i :=
  DirectSection77.parse_iff_grammar i

-- Check that the theorem concerns raw success too. Composition cannot fail here.
lemma raw (i : String) : (∃ docs, parseYamlRaw i = .ok docs) ↔ valid i := by
  rw [← expanded]
  unfold accepts parseYaml
  cases parseYamlRaw i <;> simp

#print axioms expanded
#print axioms raw
#print L4YAML.Proofs.Serialization.TraceOf.Converse.ExactSurfaceLanguage
#print L4YAML.Proofs.Serialization.TraceOf.TraceWellFormed
#print L4YAML.TokenParser.parseYamlRaw
#print L4YAML.TokenParser.parseYaml

lemma checked (i : String) : (parseYaml i).isOk = true ↔ valid i := by
  rw [← expanded]
  unfold accepts
  cases parseYaml i <;> simp

-- Finite regression witnesses below use separately scoped native computations.
lemma positive : valid "[&a x, *a]" := (checked _).mp (by native_decide)
lemma negative : ¬ valid "*x" := fun h => (by native_decide : (parseYaml "*x").isOk ≠ true) ((checked _).mpr h)
lemma emptyTag : valid "%TAG !\n---" := (checked _).mp (by native_decide)
#print axioms emptyTag
