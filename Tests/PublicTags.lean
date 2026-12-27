import L4YAML.Proofs.Schema.SchemaResolution

open L4YAML L4YAML.Schema L4YAML.Proofs.SchemaResolution
namespace PublicTags

/-- At the public resolver, only untagged plain scalars use the ordered Core table. -/
lemma untagged (s : Scalar) (h : s.tag = none) :
    scalarTag? (resolve (.scalar s)) =
      some (if s.style = .plain then Spec.CoreSchema.tag s.content else .str) := by
  simp only [resolve, scalarType, h]
  cases hs : s.style <;> first | exact coreTagCorrespondenceAll s.content | rfl

/-- Quoting preserves the whole string even when a numeric spelling matches. -/
lemma preserved (s : Scalar) (h : s.tag = none) (hs : s.style ≠ .plain) :
    resolve (.scalar s) = .str s.content := by
  simp only [resolve, scalarType, h]
  cases hstyle : s.style <;> first | rfl | exact absurd hstyle hs

/-- Explicit tags override the implicit table in every style. -/
lemma tagged (s : Scalar) (tag : String) (h : s.tag = some tag) :
    resolve (.scalar s) = resolveScalar s.content (some (normalizeTag tag)) := by
  simp only [resolve, scalarType, h]

#print axioms untagged
#print axioms preserved
#print axioms tagged
end PublicTags
