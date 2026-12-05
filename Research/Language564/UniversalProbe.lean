import L4YAML.Proofs.Serialization.TraceOf.Document
open L4YAML L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
-- An independent compiler probe of the universal goal. No admitted proof.
set_option maxHeartbeats 2000000 in
theorem anchorAlias_allTracesWellFormed : TraceWellFormed "&a\n*a" := by
  intro ev h
  obtain ⟨col, ht⟩ := h
  have target : ∀ s t (es : List Event), TLYamlStream s t es →
      s = (⟨"&a\n*a".toList, 0⟩ : SurfPos) →
      t.chars = [] → SerializationWellFormed es := by
    intro s t es hst
    induction hst with
    | single s s₁ s₂ t e₁ e₂ hp hd hs =>
      intro hstart hend
      subst s
      cases hd <;> cases hs <;> simp_all [SerializationWellFormed, WellFormedFrom]
      all_goals grind
    | suffixContinue s s₁ s₂ s₃ s₄ t e₀ e₁ e₂ e₃ hprev hsu hp hd hs ih =>
      intro hstart hend
      subst s
      grind
    | implicitContinue s s₁ s₂ s₃ t e₀ e₁ e₂ hprev hp hd hs ih =>
      intro hstart hend
      subst s
      grind
  exact target _ _ _ ht rfl rfl
#print axioms anchorAlias_allTracesWellFormed
