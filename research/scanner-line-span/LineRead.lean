module
public import L4YAML.Proofs.Foundation.SurfaceSpan
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.SurfaceSpan

lemma no_break_trans {a b c : SurfPos} {first second : List Char}
    (leftSpan : Span a b first) (rightSpan : Span b c second)
    (left : ¬ BreakBetween a b) (right : ¬ BreakBetween b c) : ¬ BreakBetween a c := by
  rintro ⟨pre,whole,ch,member,broken⟩
  have composed : Span a c (first ++ second) := by
    unfold Span at *
    rw [leftSpan,rightSpan,List.append_assoc]
  have same : pre = first ++ second := List.append_cancel_right (whole.symm.trans composed)
  subst pre
  rcases List.mem_append.mp member with onLeft | onRight
  · exact left ⟨first,leftSpan,ch,onLeft,broken⟩
  · exact right ⟨second,rightSpan,ch,onRight,broken⟩

lemma no_break_refl (s : SurfPos) : ¬ BreakBetween s s := by
  rintro ⟨pre,span,ch,member,_⟩
  have length := span_length span
  cases pre with
  | nil => cases member
  | cons c rest => simp only [List.length_cons] at length; omega

lemma no_break_single {c : Char} {rest : List Char} {before after : Nat}
    (safe : ¬ isLineBreakProp c) : ¬ BreakBetween ⟨c::rest,before⟩ ⟨rest,after⟩ := by
  rintro ⟨pre,span,ch,member,broken⟩
  have equation : [c] ++ rest = pre ++ rest := span
  have same : pre = [c] := (List.append_cancel_right equation).symm
  subst pre
  cases member with
  | head => exact safe broken
  | tail _ impossible => cases impossible

/-- A consumed character span coupled to the two ACTUAL line counters.
    This is a relation on semantic endpoints, not a second scanner/stack.
    It is usable only after a producer proves it for the real operation. -/
structure LineRead (s e : SurfPos) (before after : Nat) : Prop where
  consumed : ∃ pre, Span s e pre
  monotone : before ≤ after
  crossed : BreakBetween s e → before < after

lemma LineRead.refl (s : SurfPos) (line : Nat) : LineRead s s line line :=
  ⟨⟨[],rfl⟩,Nat.le_refl _,fun broken => (no_break_refl s broken).elim⟩

lemma LineRead.no_break {s e : SurfPos} {before after : Nat}
    (read : LineRead s e before after) (same : before = after) : ¬ BreakBetween s e := by
  intro broken
  have strict := read.crossed broken
  omega

lemma LineRead.of_strict {s e : SurfPos} {before after : Nat}
    (span : ∃ pre, Span s e pre) (strict : before < after) : LineRead s e before after :=
  ⟨span,Nat.le_of_lt strict,fun _ => strict⟩

lemma LineRead.of_unbroken {s e : SurfPos} {before after : Nat}
    (span : ∃ pre, Span s e pre) (same : before = after) (safe : ¬ BreakBetween s e) :
    LineRead s e before after :=
  ⟨span,Nat.le_of_eq same,fun broken => (safe broken).elim⟩

/-- Compose actual reads at a complete operation boundary, including a
    whole CRLF consumption. An isolated raw LF skip does not satisfy this
    relation and is not silently admitted as an atomic read. -/
lemma LineRead.trans {a b c : SurfPos} {before middle after : Nat}
    (left : LineRead a b before middle) (right : LineRead b c middle after) :
    LineRead a c before after := by
  obtain ⟨first,leftSpan⟩ := left.consumed
  obtain ⟨second,rightSpan⟩ := right.consumed
  refine ⟨⟨first ++ second,?_⟩,Nat.le_trans left.monotone right.monotone,?_⟩
  · unfold Span at *
    rw [leftSpan,rightSpan,List.append_assoc]
  · intro broken
    by_cases strict : before < after
    · exact strict
    · have firstSame : before = middle := by have := left.monotone; have := right.monotone; omega
      have secondSame : middle = after := by have := left.monotone; have := right.monotone; omega
      exact (no_break_trans leftSpan rightSpan (left.no_break firstSame) (right.no_break secondSame) broken).elim
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
