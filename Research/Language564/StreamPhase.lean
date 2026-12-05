import L4YAML.Proofs.Serialization.TraceOf.Document
open L4YAML L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed

namespace StreamPhase
def NoEnd (s : SurfPos) : Prop :=
  ∀ rest : List Char, s.chars ≠ '.' :: '.' :: '.' :: rest

theorem noEnd_step {s t : SurfPos} {ev : List Event}
    (hn : NoEnd s) (h : TLDocumentSuffix s t ev) : False := by
  cases h with
  | mk _ _ _ hm _ =>
    cases hm with
    | mk rest => exact hn rest rfl

theorem noEnd_star {s t : SurfPos} {ev : List Event}
    (hn : NoEnd s) (h : TStar TLDocumentSuffix s t ev) :
    t = s ∧ ev = [] := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ h₁ _ => exact False.elim (noEnd_step hn h₁)

theorem noEnd_plus {s t : SurfPos} {ev : List Event}
    (hn : NoEnd s) (h : TPlus TLDocumentSuffix s t ev) : False := by
  cases h with
  | mk _ _ _ _ _ h₁ _ => exact noEnd_step hn h₁

-- Stream induction consumes exactly the two local closure obligations.
-- No unproved document or prefix classification is silently assumed.
theorem liftInvariant (P : SurfPos → List Event → Prop)
    (noEnd : ∀ s es, P s es → NoEnd s)
    (hPrefix : ∀ s t es, P s es → GStar SLDocumentPrefix s t → P t es)
    (document : ∀ s t es ds, P s es → TLAnyDocument s t ds → P t (es ++ ds)) :
    ∀ {s t : SurfPos} {ev : List Event}, TLYamlStream s t ev → P s [] → P t ev := by
  have opt : ∀ {s t : SurfPos} {es ds : List Event},
      P s es → TOpt TLAnyDocument s t ds → P t (es ++ ds) := by
    intro s t es ds hp hd
    cases hd with
    | none => simpa using hp
    | some _ _ _ h => exact document _ _ _ _ hp h
  intro s t ev h
  induction h with
  | single s s₁ s₂ t e₁ e₂ hp hd hs =>
    intro hstart
    have hmid : P s₂ e₁ := by
      simpa using opt (hPrefix _ _ _ hstart hp) hd
    obtain ⟨rfl, rfl⟩ := noEnd_star (noEnd _ _ hmid) hs
    simpa using hmid
  | suffixContinue s s₁ s₂ s₃ s₄ t e₀ e₁ e₂ e₃ _ hs _ _ _ ih =>
    intro hstart
    exact False.elim (noEnd_plus (noEnd _ _ (ih hstart)) hs)
  | implicitContinue s s₁ s₂ s₃ t e₀ e₁ e₂ _ hp hd hs ih =>
    intro hstart
    have hmid := opt (hPrefix _ _ _ (ih hstart) hp) hd
    obtain ⟨rfl, rfl⟩ := noEnd_star (noEnd _ _ hmid) hs
    simpa using hmid

def AnchorPhase (s : SurfPos) (es : List Event) : Prop :=
  (s.chars = ['&', 'a', '\n', '*', 'a'] ∧ es = []) ∨
  (s.chars = ['\n', '*', 'a'] ∧ es = [.defineAnchor "a"]) ∨
  (s.chars = ['*', 'a'] ∧ es = [.defineAnchor "a"]) ∨
  (s.chars = [] ∧ es = [.defineAnchor "a", .useAlias "a"])

theorem anchorPhase_noEnd (s : SurfPos) (es : List Event) (h : AnchorPhase s es) :
    NoEnd s := by
  intro rest
  rcases h with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> simp

-- Conditional reduction of the whole-input theorem to local closure.
-- Neither closure hypothesis is discharged by this file.
theorem anchorAlias_classification_if_local
    (hPrefix : ∀ s t es, AnchorPhase s es → GStar SLDocumentPrefix s t → AnchorPhase t es)
    (document : ∀ s t es ds, AnchorPhase s es → TLAnyDocument s t ds →
      AnchorPhase t (es ++ ds))
    (ev : List Event) (h : TraceOf "&a\n*a" ev) :
    ev = [.defineAnchor "a", .useAlias "a"] := by
  obtain ⟨col, h⟩ := h
  have initial : AnchorPhase ⟨"&a\n*a".toList, 0⟩ [] := Or.inl ⟨rfl, rfl⟩
  have final := liftInvariant AnchorPhase anchorPhase_noEnd hPrefix document h initial
  rcases final with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨_, he⟩
  · simp at hc
  · simp at hc
  · simp at hc
  · exact he

#print axioms noEnd_step
#print axioms noEnd_star
#print axioms noEnd_plus
#print axioms liftInvariant
#print axioms anchorPhase_noEnd
#print axioms anchorAlias_classification_if_local
end StreamPhase
