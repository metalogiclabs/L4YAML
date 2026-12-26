import OwedSeedClosure
import L4YAML.Proofs.Serialization.TraceOf.UniqueStream
import L4YAML.Proofs.Foundation.SurfaceSpanSupply
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
namespace L4YAML.Tests.Guards.GrammarAtomicPlan

lemma blank_native {cs : List Char} (h : blankHead cs=true) :
    cs.head?.all isBlankBool=true := by
  cases cs with
  | nil => rfl
  | cons x xs =>
    simp [blankHead, isBlankBool, isWhiteSpaceBool, isSpaceBool, isTabBool,
      isLineBreakBool, isLineFeedBool, isCarriageReturnBool] at h ⊢
    rcases h with ((h|h)|h)|h <;> simp [h]

/-- A physical marker needs the following source byte, not just the three
characters of the grammar literal. The explicit body or suffix provides it. -/
lemma comments_blank {q r : SurfPos} (h : SSLComments q r) (hc : q.col≠0) :
    q.chars.head?.all isBlankBool=true := by
  have hb := sepHead_blank (comments_sepHead' h (by omega)) (by omega)
  exact blank_native hb

lemma explicit_blank {q r : SurfPos} {ev : List Event} (h : TLExplicitBody q r ev)
    (hc : q.col≠0) : q.chars.head?.all isBlankBool=true := by
  have hb := sepHead_blank (body_sepHead h (by omega)) (by omega)
  exact blank_native hb

/-- The only non-body productive parts are single markers or directives;
all whitespace/comment material is transparent to the actual logical cut. -/
inductive Atom : SurfPos → SurfPos → Prop where
  | trivia {q r} : r.chars <:+ q.chars → skipSep q=skipSep r → Atom q r
  | start {q r} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → Atom q r
  | finish {q r} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → Atom q r
  | directive {q r} : SLDirective q r → Atom q r
  | body {q r ev} : TLBareDocument q r ev → Atom q r

abbrev AtomicPlan := GStar Atom
lemma atom_single {q r : SurfPos} (h : Atom q r) : AtomicPlan q r := .cons _ _ _ h (.nil _)

lemma other_directives {q r : SurfPos} {ev : List Event} (h : TStar TLOtherDirective q r ev) :
    AtomicPlan q r := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ _ _ hd _ ih => exact .cons _ _ _ (.directive hd.1.1) ih

lemma directive_plan {q r : SurfPos} {ev : List Event} (h : TLDirectiveRun q r ev) :
    AtomicPlan q r := by
  cases h with
  | plain _ _ _ hp =>
    cases hp with | mk _ _ _ _ _ hd hr => exact .cons _ _ _ (.directive hd.1.1) (other_directives hr)
  | yaml _ _ _ _ _ _ _ h1 h2 h3 =>
    exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (other_directives h1) (.cons _ _ _ (.directive h2.1.1) (other_directives h3))

lemma atomic_body {q r : SurfPos} {ev : List Event} (h : TLExplicitBody q r ev) :
    AtomicPlan q r := by
  rcases body_cases h with h | ⟨h,_⟩
  · exact atom_single (.body h)
  · exact atom_single (.trivia (L4YAML.Proofs.SurfaceSpan.sslComments_suffix h) (sslComments_skip h))

lemma atomic_explicit {q r : SurfPos} {ev : List Event} (h : TLExplicitDocument q r ev) :
    AtomicPlan q r := by
  cases h with
  | withContent _ m _ _ hm hb =>
    have hcol : m.col≠0 := by cases hm; simp
    exact .cons _ _ _ (.start hm (explicit_blank hb hcol)) (atomic_body hb)

lemma atomic_any {q r : SurfPos} {ev : List Event} (h : TLAnyDocument q r ev) :
    AtomicPlan q r := by
  cases h with
  | bare _ _ _ h => exact atom_single (.body h)
  | explicit _ _ _ h => exact atomic_explicit h
  | directive _ _ _ h =>
    cases h with
    | mk _ _ s₂ _ _ _ hr hm hb =>
      have hc : s₂.col≠0 := by cases hm; simp
      exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (directive_plan hr) (.cons _ _ _ (.start hm (explicit_blank hb hc)) (atomic_body hb))

lemma comment_atom {q r : SurfPos} (h : SLComment q r) : Atom q r :=
  .trivia (L4YAML.Proofs.SurfaceSpan.slComment_suffix h) (slComment_skip h)

lemma atomic_suffix {q r : SurfPos} {ev : List Event} (h : TLDocumentSuffix q r ev) :
    AtomicPlan q r := by
  cases h with
  | mk _ m _ hm hs =>
    have hc : m.col≠0 := by cases hm; simp
    exact .cons _ _ _ (.finish hm (comments_blank hs hc)) (atom_single (.trivia (L4YAML.Proofs.SurfaceSpan.sslComments_suffix hs) (sslComments_skip hs)))

lemma atomic_chain {flag : Bool} {q r : SurfPos} {ev : List Event} (h : Chain flag q r ev) :
    AtomicPlan q r := by
  induction h with
  | nil => exact .nil _
  | skip _ _ _ _ _ hc _ ih => exact .cons _ _ _ (comment_atom hc) ih
  | suffix _ _ _ _ _ _ hs _ ih => exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (atomic_suffix hs) ih
  | explicit _ _ _ _ _ _ hx _ ih => exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (atomic_explicit hx) ih
  | doc _ _ _ _ _ hd _ ih => exact L4YAML.Proofs.Serialization.TraceOf.gstar_append (atomic_any hd) ih

theorem atomic_source_plan {i : String} {ev : List Event} (h : TraceOf i ev) :
    ∃ col, AtomicPlan (behindMark i.toList) ⟨[],col⟩ := by
  obtain ⟨col,ht⟩ := h
  obtain ⟨s₀,hpre,k⟩ := stream_chain ht
  have hch := k (.nil false _)
  have hm := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  exact ⟨col,L4YAML.Proofs.Serialization.TraceOf.gstar_append (gstar_mono (fun _ _ h => comment_atom h) hm) (atomic_chain hch)⟩

#print axioms atomic_source_plan
end L4YAML.Tests.Guards.GrammarAtomicPlan
