import L4YAML.Proofs.Serialization.TraceOf.Document
open L4YAML L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed

namespace PrefixClassification
-- First missing inversion in the previous all-traces proof:
-- a property/alias indicator cannot be consumed as a document prefix.
-- Prove the single-step and star form, including epsilon prefixes.
set_option maxHeartbeats 2000000 in
lemma comment_not_at_indicator {c : Char} {rest : List Char} {col : Nat} {t : SurfPos}
    (hc : c = '&' ∨ c = '*') :
    ¬ SLComment ⟨c :: rest, col⟩ t := by
  intro h
  rcases hc with rfl | rfl <;>
    grind [cases SLComment, cases SSeparateInLine, cases GPlus, cases SSWhite,
      cases GOpt, cases SCNbCommentText, cases SBComment, cases SBBreak]

lemma comments_stay_at_indicator {c : Char} {rest : List Char} {col : Nat} {t : SurfPos}
    (hc : c = '&' ∨ c = '*') (h : GStar SLComment ⟨c :: rest, col⟩ t) :
    t = ⟨c :: rest, col⟩ := by
  cases h with
  | nil => rfl
  | cons _ _ _ h₁ _ => exact False.elim (comment_not_at_indicator hc h₁)

lemma prefix_stays_at_indicator {c : Char} {rest : List Char} {col : Nat} {t : SurfPos}
    (hc : c = '&' ∨ c = '*') (h : SLDocumentPrefix ⟨c :: rest, col⟩ t) :
    t = ⟨c :: rest, col⟩ := by
  rcases hc with rfl | rfl <;>
    cases h <;> first | rfl | exact comments_stay_at_indicator (by simp) ‹GStar SLComment _ _›

lemma prefixes_stay_at_indicator {c : Char} {rest : List Char} {col : Nat} {t : SurfPos}
    (hc : c = '&' ∨ c = '*') (h : GStar SLDocumentPrefix ⟨c :: rest, col⟩ t) :
    t = ⟨c :: rest, col⟩ := by
  have aux : ∀ a b, GStar SLDocumentPrefix a b →
      a = (⟨c :: rest, col⟩ : SurfPos) → b = ⟨c :: rest, col⟩ := by
    intro a b h
    induction h with
    | nil => exact id
    | cons s m e h₁ _ ih =>
      intro he
      subst s
      exact ih (prefix_stays_at_indicator hc h₁)
  exact aux _ _ h rfl

#print axioms comment_not_at_indicator
#print axioms comments_stay_at_indicator
#print axioms prefix_stays_at_indicator
#print axioms prefixes_stay_at_indicator
end PrefixClassification
