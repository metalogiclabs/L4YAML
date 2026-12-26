import Tests.Guards.Proofs.OwedStatement
import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.OwedHashBoundary

/-- A separator cannot begin at a naked hash off column zero. The scanner's
plain collector can already have consumed its preceding blank. -/
lemma naked_hash_no_sep {n k : Nat} {c : YamlContext} {r : List Char} {t : SurfPos}
    (hk : 0 < k) : ¬ SSeparate n c ⟨'#' :: r,k⟩ t := by
  intro h
  have hhead := sep_sepHead h (by exact hk)
  simp [SepHead] at hhead
  omega

lemma naked_hash_opt_sep {n k : Nat} {c : YamlContext} {r : List Char} {t : SurfPos}
    (hk : 0 < k) (h : GOpt (SSeparate n c) ⟨'#' :: r,k⟩ t) : t = ⟨'#' :: r,k⟩ := by
  cases h with
  | none => rfl
  | some _ h => exact (naked_hash_no_sep hk h).elim

lemma naked_hash_no_flow_tail {n k : Nat} {c : YamlContext} {b : Bool} {r : List Char}
    {t : SurfPos} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (hk : 0 < k) : ¬ FlowTail n c b ⟨'#' :: r,k⟩ t ev := by
  intro h
  unfold FlowTail at h
  cases h with
  | mk _ m _ _ _ hsep hrest =>
    obtain ⟨hopt,rfl⟩ := hsep
    have he := naked_hash_opt_sep hk hopt
    subst m
    cases hrest with
    | left _ _ _ hclose =>
      obtain ⟨hlit,_⟩ := hclose
      cases b <;> cases hlit
    | right _ _ _ hcomma =>
      cases hcomma with
      | mk _ _ _ _ _ hcomma _ =>
        obtain ⟨hlit,_⟩ := hcomma
        cases hlit

lemma naked_hash_no_inline_colon {k : Nat} {r : List Char} {t : SurfPos}
    (hk : 0 < k) : ¬ RSeq (GOpt SSeparateInLine) (GLit ':') ⟨'#' :: r,k⟩ t := by
  intro ⟨m,hs,hc⟩
  have he : m = ⟨'#' :: r,k⟩ :=
    naked_hash_opt_sep (n := 0) (c := .flowKey) hk hs
  subst m
  cases hc

lemma naked_hash_no_colon {n k : Nat} {c : YamlContext} {r : List Char} {t : SurfPos}
    {P : TRel} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (hk : 0 < k) : ¬ TSeq (OSep n c) (TSeq (Lift (GLit ':')) P) ⟨'#' :: r,k⟩ t ev := by
  intro h
  cases h with
  | mk _ m _ _ _ hs ht =>
    obtain ⟨hs,rfl⟩ := hs
    have he := naked_hash_opt_sep hk hs
    subst m
    cases ht with
    | mk _ _ _ _ _ hc _ =>
      obtain ⟨hc,_⟩ := hc
      cases hc

lemma finished_hash_entry_identity {n k : Nat} {c : YamlContext} {r : List Char}
    {t : SurfPos} {i : String} {s : L4YAML.Scanner.ScannerState} {b : Bool}
    {v : YamlToken} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (hk : 0 < k) (hv : ((realToks s).head?.map (·.val)) = some v)
    (hf : finished v = true)
    (h : (FlowEntry n c i s b).1 ⟨'#' :: r,k⟩ t ev) :
    t = ⟨'#' :: r,k⟩ ∧ ev = [] := by
  unfold FlowEntry at h
  rw [hv] at h
  cases v <;> simp [finished] at hf
  all_goals
    simp only [hf, if_true] at h
    cases h with
    | left _ _ _ h => exact h
    | right _ _ _ h =>
      split at h
      · obtain ⟨_,h⟩ := h
        cases h with
        | mk _ _ _ _ _ hc _ =>
          exact (naked_hash_no_inline_colon hk hc.1).elim
      · exact (naked_hash_no_colon hk h).elim

lemma finished_hash_no_flow_inner {n k : Nat} {c : YamlContext} {r : List Char}
    {t : SurfPos} {i : String} {s : L4YAML.Scanner.ScannerState} {stack : List Bool}
    {v : YamlToken} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (hk : 0 < k) (hv : ((realToks s).head?.map (·.val)) = some v)
    (hf : finished v = true) : ¬ FlowInner n c i s stack ⟨'#' :: r,k⟩ t ev := by
  intro h
  cases stack with
  | nil => exact h
  | cons b bs =>
    change TSeq (TAlt (TSeq (FlowEntry n c i s b).1 (FlowTail n c b))
      (FlowEntry n c i s b).2) (FlowOuter n c bs) _ _ _ at h
    cases h with
    | mk _ _ _ _ _ hi _ =>
      cases hi with
      | left _ _ _ hi =>
        cases hi with
        | mk _ m _ _ _ he ht =>
          obtain ⟨hm,_⟩ := finished_hash_entry_identity hk hv hf he
          subst m
          exact naked_hash_no_flow_tail hk ht
      | right _ _ _ hi =>
        unfold FlowEntry at hi
        rw [hv] at hi
        cases v <;> simp [finished] at hf
        all_goals exact hi

lemma finished_hash_no_cursor {k : Nat} {r : List Char}
    {i : String} {s : L4YAML.Scanner.ScannerState} {v : YamlToken}
    (hk : 0 < k) (hp : surf i s = ⟨'#' :: r,k⟩)
    (hflow : s.flowLevel ≠ 0) (hv : ((realToks s).head?.map (·.val)) = some v)
    (hf : finished v = true) : ¬ Cursor i s := by
  intro ⟨fin,ev,h,_⟩
  rw [hp] at h
  cases h with
  | mk _ _ _ _ _ hhead _ =>
    unfold Head at hhead
    rw [if_neg hflow] at hhead
    unfold FlowHead at hhead
    cases hhead with
    | left _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hh _ => exact finished_hash_no_flow_inner hk hv hf hh
    | right _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hh _ => exact finished_hash_no_flow_inner hk hv hf hh

#print axioms finished_hash_no_cursor
#print axioms naked_hash_no_flow_tail
#print axioms naked_hash_no_sep
end L4YAML.Tests.Guards.OwedHashBoundary
