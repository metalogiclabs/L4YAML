import TypedFlowClosure
open L4YAML
open L4YAML.Tests.Guards.TypedFlowClosure
namespace L4YAML.Tests.Guards.TypedStackSpan

/-- A typed transition that never drops below a fixed floor retains the
entire prefix of the stack below that floor, not merely its length. -/
lemma step_floor {k : Nat} {a b : List Bool} {t : YamlToken}
    (h : checkedStep (some a) t = some b) (ha : k ≤ a.length)
    (hb : k ≤ b.length) : b.take k = a.take k := by
  cases t <;> simp [checkedStep] at h
  all_goals try (subst b; rfl)
  all_goals try (subst b; exact List.take_append_of_le_length ha)
  all_goals
    obtain ⟨_,rfl⟩ := h
    rw [List.length_dropLast] at hb
    rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left hb]

/-- A floor read at each prefix of a token span. -/
def Floor (initial : List Bool) (L : List YamlToken) (k : Nat) : Prop :=
  ∀ pre tail, L = pre ++ tail →
    ∃ stack, pre.foldl checkedStep (some initial) = some stack ∧ k ≤ stack.length

lemma fold_floor {initial final : List Bool} {L : List YamlToken} {k : Nat}
    (h : L.foldl checkedStep (some initial) = some final)
    (hf : Floor initial L k) : final.take k = initial.take k := by
  induction L generalizing initial with
  | nil => simp at h; subst final; rfl
  | cons t L ih =>
    obtain ⟨a,ha,haLen⟩ := hf [] (t :: L) rfl
    simp at ha
    subst a
    obtain ⟨b,hb,hbLen⟩ := hf [t] L rfl
    change checkedStep (some initial) t = some b at hb
    have hf' : Floor b L k := by
      intro pre tail he
      obtain ⟨q,hq,hlen⟩ := hf (t :: pre) tail (by rw [he]; rfl)
      rw [List.foldl_cons,hb] at hq
      exact ⟨q,hq,hlen⟩
    rw [List.foldl_cons,hb] at h
    exact (ih h hf').trans (step_floor hb haLen hbLen)

/-- At equal depth, a well-typed span that never crosses below its starting
depth preserves the entire starting stack. -/
lemma balanced_span {initial final : List Bool} {L : List YamlToken}
    (h : L.foldl checkedStep (some initial) = some final)
    (hf : Floor initial L initial.length) (hlen : final.length = initial.length) :
    final = initial := by
  have htake := fold_floor h hf
  rwa [List.take_of_length_le (by omega : final.length ≤ initial.length),
    List.take_of_length_le (Nat.le_refl _ : initial.length ≤ initial.length)] at htake

/-- If a flow parser never pops its own opening bracket and consumes a
depth-preserving span, a subsequent typed closer must be the opener's kind. -/
lemma matching_after_span {outer : List Bool} {inside suffix : List YamlToken}
    {closer opener : Bool} {final : List Bool}
    (h : inside.foldl checkedStep (some (outer ++ [opener])) = some final)
    (hf : Floor (outer ++ [opener]) inside (outer ++ [opener]).length)
    (hlen : final.length = (outer ++ [opener]).length)
    (hc : ((if closer then YamlToken.flowSequenceEnd else .flowMappingEnd) :: suffix).foldl checkedStep (some final) = some []) :
    closer = opener := by
  have he := balanced_span h hf hlen
  subst final
  cases opener <;> cases closer <;> simp_all [checkedStep, List.foldl_cons, fold_none]

#print axioms matching_after_span
end L4YAML.Tests.Guards.TypedStackSpan
