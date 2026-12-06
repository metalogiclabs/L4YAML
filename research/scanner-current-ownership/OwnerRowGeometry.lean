module
public import OwnerSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Scanner

lemma marked_row {sc : ScannerState} {column : Nat}
    (marked : column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc) :
    ∃ level : Fin sc.indents.size, width sc level = column := by
  obtain ⟨i,_,c,_,atColumn,rfl⟩ := L4YAML.Proofs.RegisterWitness.markedCols_mem.mp marked
  rw [L4YAML.Proofs.PendingKeySound.indentColumns_getElem?] at atColumn
  cases atRow : sc.indents[i]? with
  | none => simp [atRow] at atColumn
  | some entry =>
    have inBounds := (Array.getElem?_eq_some_iff.mp atRow).1
    refine ⟨⟨i,inBounds⟩,?_⟩
    rw [Array.getElem?_eq_getElem inBounds] at atColumn
    simp only [Option.map_some,Option.some.injEq] at atColumn
    exact congrArg Int.toNat atColumn

/-- Between adjacent real stack rows there is no third ancestor column.
    This discharges the mapping builder's domain condition from actual
    scanner monotonicity, independently of any source-owner theorem. -/
lemma adjacent_ancestors {sc : ScannerState} {parent child : Fin sc.indents.size}
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (adjacent : child.val = parent.val + 1) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column < width sc child → column ≤ width sc parent := by
  intro column mark below
  obtain ⟨level,atColumn⟩ := marked_row mark
  by_cases lowerIndex : level.val < child.val
  · have beforeParent : level.val ≤ parent.val := by omega
    have ordered := mono.le_last parent.val parent.isLt level.val level.isLt beforeParent
    rw [←atColumn]
    exact Int.toNat_le_toNat ordered
  · have aboveChild : child.val ≤ level.val := by omega
    have ordered := mono.le_last level.val level.isLt child.val child.isLt aboveChild
    have notBelow : width sc child ≤ column := by
      rw [←atColumn]
      exact Int.toNat_le_toNat ordered
    omega

lemma adjacent_value_ancestors {sc : ScannerState} {parent child : Fin sc.indents.size}
    (mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (adjacent : child.val = parent.val + 1)
    (consumed : width sc child ∉ L4YAML.Proofs.RegisterWitness.markedCols sc) :
    ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
      column ≤ width sc child → column ≤ width sc parent := by
  intro column mark bound
  have different : column ≠ width sc child := by intro eq; exact consumed (eq ▸ mark)
  exact adjacent_ancestors mono adjacent column mark (Nat.lt_of_le_of_ne bound different)

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
