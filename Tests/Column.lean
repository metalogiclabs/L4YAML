import L4YAML.Proofs.Coupling.CouplingBridge
import L4YAML.Proofs.Serialization.TraceOf.Node

open L4YAML L4YAML.Surface L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf

namespace ImplicitKeyAudit

private lemma limits {a : Nat} {pre : List Char} (h : ColAt a pre) :
    a ≤ colOf pre ∧ colOf pre ≤ a + 1 := by
  rcases h with h | ⟨-, h, e⟩ <;> omega

/-- Exactly the extra relation needed for width equality when both endpoints
    independently satisfy ColAt. The offset is zero or one (a leading BOM). -/
theorem sameOffset {pre mid : List Char} {a b : Nat}
    (h : ColAt a pre) (k : ColAt b (pre ++ mid))
    (line : ∀ ch ∈ mid, (ch == '\n' || ch == '\r') = false) :
    (colOf pre - a = colOf (pre ++ mid) - b) ↔ b = a + mid.length := by
  have := limits h
  have := limits k
  have := colOf_append pre mid line
  omega

theorem spanOfOffsets {pre mid : List Char} {s t : SurfPos} {a b : Nat}
    (h : ColAt a pre) (k : ColAt b (pre ++ mid))
    (consumed : s.chars = mid ++ t.chars) (line : KeyOneLine s t)
    (agree : colOf pre - a = colOf (pre ++ mid) - b) :
    ImplicitKeySpan s t ↔ b ≤ a + 1024 := by
  have noBreak : ∀ ch ∈ mid, (ch == '\n' || ch == '\r') = false := by
    simp [KeyOneLine, consumed] at line
    exact line
  rw [(sameOffset h k noBreak).mp agree]
  simp [ImplicitKeySpan, consumed]

/-- Independent ColAt endpoints permit a spurious one-character discount
    on the first line. This is a model of the premises, not a scanner run. -/
theorem mixedOffset :
    ∃ pre mid : List Char, ∃ a b : Nat,
      ColAt a pre ∧ ColAt b (pre ++ mid) ∧
      (∀ ch ∈ mid, (ch == '\n' || ch == '\r') = false) ∧
      mid.length = 1025 ∧ b = a + 1024 := by
  let pre := ['\uFEFF', '[']
  let mid := List.replicate 1025 'a'
  have line : ∀ ch ∈ mid, (ch == '\n' || ch == '\r') = false := by
    intro ch hm
    have eq : ch = 'a' := (List.mem_replicate.mp hm).2
    subst ch
    rfl
  have two : colOf pre = 2 := rfl
  refine ⟨pre, mid, 2, 1026, Or.inl two.symm, Or.inr ⟨rfl, ?_, ?_⟩, line, ?_, rfl⟩
  · rw [colOf_append pre mid line, two, List.length_append]
    rfl
  · rw [List.length_append, show mid.length = 1025 from List.length_replicate]; rfl
  · exact List.length_replicate

#print axioms sameOffset
#print axioms spanOfOffsets
#print axioms mixedOffset
end ImplicitKeyAudit
