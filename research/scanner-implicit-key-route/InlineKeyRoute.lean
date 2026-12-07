module
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed

/-- An actual nonzero-column colon cannot start `[79]`. -/
lemma no_comments_at_inline_colon {cs : List Char} {col : Nat} {e : SurfPos}
    (nonzero : col ≠ 0) : ¬ SSLComments ⟨':'::cs,col⟩ e := by
  intro comments
  rcases sslComments_shape' comments with ⟨_,zero⟩ | separator
  · exact nonzero zero
  · simp [SepHead] at separator

/-- A finished sequence followed immediately by its real key colon cannot
    close through `[79]`. Hence the old FlowRoute has no closable instance
    on this input. This pays only this route component: ownership and the
    subsequent actual colon producer still need the original map context.
    A sequence witness is a premise; universal future-key production is OPEN. -/
lemma FlowRoute.of_inline_sequence_key {start base colon value : SurfPos} {m : Nat}
    {prior events : List Event}
    (sequence : TFlowSequence m .flowOut base colon events)
    (delimiter : GLit ':' colon value) (nonzero : colon.col ≠ 0) :
    FlowRoute start base m prior := by
  intro ending found content mid comments
  obtain ⟨leftEnd,left⟩ := seq_lit sequence
  cases content with
  | plain _ _ _ _ plain =>
    exact (plain_not_lit plain left (by decide) (by decide)).elim
  | flowSeq _ _ _ _ _ other =>
    have determinism : SeqDet m .flowOut base := (allDet m _ base (Nat.le_refl _) .flowOut).1.2.2.2.2.1
    have same : ending = colon := (determinism other sequence).1
    subst ending
    cases delimiter
    exact (no_comments_at_inline_colon nonzero comments).elim
  | flowMap _ _ _ _ _ mapping =>
    obtain ⟨_,right⟩ := map_lit mapping
    cases left
    cases right
  | singleQ _ _ _ _ quoted =>
    obtain ⟨_,right⟩ := sq_lit quoted
    cases left
    cases right
  | doubleQ _ _ _ _ quoted =>
    obtain ⟨_,right⟩ := dq_lit quoted
    cases left
    cases right
end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
end
