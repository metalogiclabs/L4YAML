import GrammarCollectionLanding
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
namespace L4YAML.Tests.Guards.GrammarCollectionTrail

lemma map_tail_append {n : Nat} {q r f : SurfPos} {ev ev' : List Event} :
    (h : TCompactMapTail n q r ev) → (ht : TCompactMapTail n r f ev') →
    TCompactMapTail n q f (ev++ev')
  | .nil _ _, ht => by simpa using ht
  | .cons _ _ _ _ _ _ _ hi hc he htail, ht => by
    simpa only [List.append_assoc] using TCompactMapTail.cons _ _ _ _ _ _ _ hi hc he (map_tail_append htail ht)

lemma seq_tail_append {n : Nat} {q r f : SurfPos} {ev ev' : List Event} :
    (h : TCompactSeqTail n q r ev) → (ht : TCompactSeqTail n r f ev') →
    TCompactSeqTail n q f (ev++ev')
  | .nil _ _, ht => by simpa using ht
  | .cons _ _ _ _ _ _ _ _ hi hl hn he htail, ht => by
    simpa only [List.append_assoc] using TCompactSeqTail.cons _ _ _ _ _ _ _ _ hi hl hn he (seq_tail_append htail ht)

/-- The retained map history is itself a complete original collection
derivation, not an approximation to the grammar or a token list. -/
theorem MapTrail.derivation {n : Nat} {first r : SurfPos} (h : MapTrail n first r) :
    ∃ ev, TCompactMap n first r ev := by
  induction h with
  | entry he => exact ⟨_, .mk _ _ _ _ _ _ he (.nil _ _)⟩
  | next _ hi hc he ih =>
    obtain ⟨ev,h⟩ := ih
    cases h with
    | mk _ _ _ _ _ _ hfirst htail =>
      exact ⟨_,.mk _ _ _ _ _ _ hfirst (map_tail_append htail
        (.cons _ _ _ _ _ _ _ hi hc he (.nil _ _)))⟩

/-- The retained sequence history has the original grammar derivation too,
including its real dash separators and nested entry bodies. -/
theorem SeqTrail.derivation {n : Nat} {first r : SurfPos} (h : SeqTrail n first r) :
    ∃ ev, TCompactSeq n first r ev := by
  induction h with
  | entry hl hn he => exact ⟨_,.mk _ _ _ _ _ _ _ hl hn he (.nil _ _)⟩
  | next _ hi hl hn he ih =>
    obtain ⟨ev,h⟩ := ih
    cases h with
    | mk _ _ _ _ _ _ _ hfirst hnfirst hefirst htail =>
      exact ⟨_,.mk _ _ _ _ _ _ _ hfirst hnfirst hefirst
        (seq_tail_append htail (.cons _ _ _ _ _ _ _ _ hi hl hn he (.nil _ _)))⟩

#print axioms MapTrail.derivation
#print axioms SeqTrail.derivation
end L4YAML.Tests.Guards.GrammarCollectionTrail
