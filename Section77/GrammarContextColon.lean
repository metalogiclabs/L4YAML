import GrammarColonReceipt
import GrammarContextTape
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.NodeProduction
open L4YAML.Tests.Guards.GrammarContextTape
open L4YAML.Tests.Guards.GrammarTapeNext
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarContextColon


open L4YAML.Proofs.StructureProduction

lemma neutral_seek_colon {s m q : SurfPos} (h : Neutral s m)
    (hq : skipSep s = q) (hch : q.chars.head? = some ':') :
    skipSep m = q ∨ GLit ':' q m := by
  have he : (skipSep s).chars.head? = some ':' := hq ▸ hch
  cases h with
  | sep h => exact .inl ((sep_skip h).symm.trans hq)
  | inlineSep h => exact .inl ((sepInLine_skip h).symm.trans hq)
  | indent h => exact .inl ((sindent_skip h).symm.trans hq)
  | comments h => exact .inl ((sslComments_skip h).symm.trans hq)
  | lineComment h => exact .inl ((slComment_skip h).symm.trans hq)
  | docPrefix h =>
    cases h with
    | comments _ _ h => exact .inl ((gstar_slComment_skip h).symm.trans hq)
    | bom _ _ _ _ => simp [skipSep,skip] at he
  | emptyNode h => cases h; exact .inl hq
  | directive h => cases h <;> simp [skipSep,skip] at he
  | docStart h => cases h <;> simp [skipSep,skip] at he
  | docEnd h => cases h <;> simp [skipSep,skip] at he
  | quotedSingle h _ =>
    cases h with
    | mk _ _ _ hl _ _ => cases hl; simp [skipSep,skip] at he
  | quotedDouble h =>
    cases h with
    | mk _ _ _ hl _ _ => cases hl; simp [skipSep,skip] at he
  | literal h _ => cases h <;> simp [skipSep,skip] at he
  | folded h _ => cases h <;> simp [skipSep,skip] at he
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip] at he
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip] at he
  | alias h => obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip] at he
  | dash h => cases h; simp [skipSep,skip] at he
  | question h => cases h; simp [skipSep,skip] at he
  | comma h => cases h; simp [skipSep,skip] at he
  | colon h =>
    have hs : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [hs] at hq
    subst q
    exact .inr h

lemma fragment_seek_colon {s m q : SurfPos} {a b : List Bool}
    (h : Fragment s m a b) (hq : skipSep s = q) (hch : q.chars.head? = some ':')
    (hflow : (!a.isEmpty) = true) (hfollow : q.chars[1]?.any isFlowIndicatorBool = true) :
    a = b ∧ (skipSep m = q ∨ GLit ':' q m) := by
  have he : (skipSep s).chars.head? = some ':' := hq ▸ hch
  cases h with
  | neutral h => exact ⟨rfl,neutral_seek_colon h hq hch⟩
  | plain h hmode =>
    rw [skipSep_stop (contentHead_sepStop (plain_contentHead h))] at he
    obtain ⟨_,hf,_⟩ := plain_steps h
    cases hf with
    | nonIndicator ch rest col _ hi =>
      simp at he; subst ch
      exact (hi (by decide)).elim
    | dashSafe _ _ _ _ => simp at he
    | questionSafe _ _ _ _ => simp at he
    | colonSafe next rest col hs =>
      have hq' : skipSep ⟨':' :: next :: rest,col⟩ = ⟨':' :: next :: rest,col⟩ := by simp [skipSep,skip]
      rw [hq'] at hq; subst q
      simp at hfollow
      have hc : inside _ = true := hmode.symm.trans hflow
      cases ‹YamlContext› <;> simp [inside] at hc
      all_goals exact (hs.2 ((isFlowIndicator_iff next).mp hfollow)).elim
  | seqOpen h => cases h; simp [skipSep,skip] at he
  | seqClose h => cases h; simp [skipSep,skip] at he
  | mapOpen h => cases h; simp [skipSep,skip] at he
  | mapClose h => cases h; simp [skipSep,skip] at he

lemma tape_seek_colon {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some ':')
    (hflow : (!a.isEmpty) = true) (hfollow : q.chars[1]?.any isFlowIndicatorBool = true) :
    (a = b ∧ skipSep f = q) ∨ ∃ r, GLit ':' q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := fragment_seek_colon h hq hch hflow hfollow
    rcases hh with hq2 | hd
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq hflow with ⟨rfl,hm⟩ | ⟨r,hd,ht⟩
    · exact ih2 hm hflow
    · exact .inr ⟨r,hd,.append ht hr⟩



#print axioms tape_seek_colon
end L4YAML.Tests.Guards.GrammarContextColon
