import Bridge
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
  cases parseYaml i <;> simp <;> rfl

-- Finite regression witnesses below use separately scoped native computations.
lemma positive : valid "[&a x, *a]" := (checked _).mp (by native_decide)
lemma negative : ¬ valid "*x" := fun h => (by native_decide : (parseYaml "*x").isOk ≠ true) ((checked _).mpr h)
lemma emptyTag : valid "%TAG !\n---" := (checked _).mp (by native_decide)
#print axioms emptyTag
lemma replay0 : ¬ valid "- |\n\t" := fun h => (by native_decide : (parseYaml "- |\n\t").isOk ≠ true) ((checked _).mpr h)
lemma replay1 : valid " -\n---" := (checked _).mp (by native_decide)
lemma replay2 : ¬ valid "[a\n:]" := fun h => (by native_decide : (parseYaml "[a\n:]").isOk ≠ true) ((checked _).mpr h)
lemma replay3 : ¬ valid ">\n #\n-" := fun h => (by native_decide : (parseYaml ">\n #\n-").isOk ≠ true) ((checked _).mpr h)
lemma replay4 : ¬ valid "|\n \nx" := fun h => (by native_decide : (parseYaml "|\n \nx").isOk ≠ true) ((checked _).mpr h)
lemma replay5 : valid "?\n :" := (checked _).mp (by native_decide)
lemma replay6 : valid "k: &a\n&b :\n c\n" := (checked _).mp (by native_decide)
lemma replay7 : valid "k: &a\n!t :\n c\n" := (checked _).mp (by native_decide)
lemma replay8 : valid "k: !t\n&b :\n c\n" := (checked _).mp (by native_decide)
lemma replay9 : valid "k: &a\n &b :\n  c\n" := (checked _).mp (by native_decide)
lemma replay10 : valid "k: &a # c\n&b :\n c\n" := (checked _).mp (by native_decide)
lemma replay11 : valid "? &a\n&b :\n c\n" := (checked _).mp (by native_decide)
lemma replay12 : valid "  &a\n &b :\n  c\n" := (checked _).mp (by native_decide)
lemma replay13 : valid "k: &a\n&b !t :\n c\n" := (checked _).mp (by native_decide)
lemma replay14 : valid "k: &a\n!t &b :\n c\n" := (checked _).mp (by native_decide)
lemma replay15 : ¬ valid "- &a\n!t :\n c\n" := fun h => (by native_decide : (parseYaml "- &a\n!t :\n c\n").isOk ≠ true) ((checked _).mpr h)
lemma replay16 : valid "?- *x" := (checked _).mp (by native_decide)
lemma replay17 : valid "a\n--- &x\n- *x" := (checked _).mp (by native_decide)
lemma replay18 : ¬ valid "*x" := fun h => (by native_decide : (parseYaml "*x").isOk ≠ true) ((checked _).mpr h)
lemma replay19 : ¬ valid "!h!x" := fun h => (by native_decide : (parseYaml "!h!x").isOk ≠ true) ((checked _).mpr h)
lemma replay20 : valid "%TAG !\n---" := (checked _).mp (by native_decide)
lemma replay21 : valid "%TAG !!\n---" := (checked _).mp (by native_decide)
lemma replay22 : valid "%TAG !e!\n---" := (checked _).mp (by native_decide)
lemma replay23 : valid "%TAG !e! tag:example.com,2026:\n--- !e!ok v" := (checked _).mp (by native_decide)

#print axioms replay15
#print axioms replay20

-- This corollary speaks about success, not formatting or node meanings.
lemma event_iff (i : String) :
    (L4YAML.Events.streamToEvents i).isOk = true ↔ valid i := by
  rw [MathGraphAudit.event_acceptance, ← raw]
  cases parseYamlRaw i <;> simp <;> rfl
#print axioms event_iff
