import GrammarTapeEof
import Tests.Guards.Proofs.OwedHereFlow
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarReceiptTape
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarTapeEof
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeBracketCut

def IsBracket (c : Char) : Prop := c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}'

/-- At a bracket landing, every neutral grammar fragment in front of it must
be transparent. A scalar cannot begin with a flow bracket. -/
lemma neutral_transparent_at_bracket {s m q : SurfPos} {c : Char}
    (h : Neutral s m) (hc : IsBracket c) (hq : skipSep s = q)
    (hch : q.chars.head? = some c) : skipSep m = q := by
  have he : (skipSep s).chars.head? = some c := hq ▸ hch
  cases h with
  | sep h => exact (sep_skip h).symm.trans hq
  | inlineSep h => exact (sepInLine_skip h).symm.trans hq
  | indent h => exact (sindent_skip h).symm.trans hq
  | comments h => exact (sslComments_skip h).symm.trans hq
  | lineComment h => exact (slComment_skip h).symm.trans hq
  | docPrefix h =>
    cases h with
    | comments _ _ h => exact (gstar_slComment_skip h).symm.trans hq
    | bom _ _ _ _ =>
      simp [skipSep,skip] at he
      exfalso
      subst c
      simp [IsBracket] at hc
  | emptyNode h => cases h; exact hq
  | plain h =>
    have hstop := contentHead_sepStop (plain_contentHead h)
    rw [skipSep_stop hstop] at he
    obtain ⟨_,hf,_⟩ := plain_steps h
    cases hf with
    | nonIndicator ch rest col _ hi =>
      simp at he
      subst ch
      rcases hc with rfl | rfl | rfl | rfl <;> exact (hi (by decide)).elim
    | dashSafe _ _ _ _ => simp at he; subst c; simp [IsBracket] at hc
    | colonSafe _ _ _ _ => simp at he; subst c; simp [IsBracket] at hc
    | questionSafe _ _ _ _ => simp at he; subst c; simp [IsBracket] at hc
  | directive h =>
    cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc
  | docStart h =>
    cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc
  | docEnd h =>
    cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc
  | quotedSingle h _ =>
    cases h with
    | mk _ _ _ hl _ _ => cases hl <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc
  | quotedDouble h =>
    cases h with
    | mk _ _ _ hl _ _ => cases hl <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc
  | literal h _ => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc
  | folded h _ => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip] at he; subst c; simp [IsBracket] at hc
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip] at he; subst c; simp [IsBracket] at hc
  | alias h => obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip] at he; subst c; simp [IsBracket] at hc
  | dash h => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc
  | question h => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc
  | colon h => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc
  | comma h => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [IsBracket] at hc

/-- Structural grammar fragment at a bracket landing, or a transparent non-structural fragment. -/
lemma fragment_seek {s m q : SurfPos} {a b : List Bool} {c : Char}
    (h : Fragment s m a b) (hc : IsBracket c) (hq : skipSep s = q) (hch : q.chars.head? = some c) :
    (a = b ∧ skipSep m = q) ∨ Bracket c q m a b := by
  cases h with
  | neutral h => exact .inl ⟨rfl,neutral_transparent_at_bracket h hc hq hch⟩
  | seqOpen h =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq
    subst q
    cases h
    simp at hch
    subst c
    exact .inr (.openSeq (.mk _ _))
  | seqClose h =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq
    subst q
    cases h
    simp at hch
    subst c
    exact .inr (.closeSeq (.mk _ _))
  | mapOpen h =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq
    subst q
    cases h
    simp at hch
    subst c
    exact .inr (.openMap (.mk _ _))
  | mapClose h =>
    have he : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [he] at hq
    subst q
    cases h
    simp at hch
    subst c
    exact .inr (.closeMap (.mk _ _))

/-- Seek a typed bracket through any derivation-built tape. -/
theorem tape_seek {s f q : SurfPos} {a b : List Bool} {c : Char}
    (h : Tape s f a b) (hc : IsBracket c) (hq : skipSep s = q) (hch : q.chars.head? = some c) :
    (a = b ∧ skipSep f = q) ∨ ∃ r k, Bracket c q r a k ∧ Tape r f k b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    rcases fragment_seek h hc hq hch with hh | hb
    · exact .inl hh
    · exact .inr ⟨_,_,hb,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨hab,hm⟩ | ⟨r,k,hb,ht⟩
    · subst hab
      exact ih2 hm
    · exact .inr ⟨r,k,hb,.append ht hr⟩

/-- A successful scanner step on any bracket transports the new grammar tape cut.
The grammar side supplies the exact kind, the actual scanner side supplies its
real step and the real state; no reconstructed cursor or global Owed premise. -/
theorem tape_cut_bracket_step {i : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hn : scanNextToken s = .ok (some t)) (hc : IsBracket c) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r =>
      simp at hhead
      subst x
      rcases hc with rfl | rfl | rfl | rfl <;> simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq, L4YAML.Tests.Guards.OwedHere.surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek ht hc hland hhead with ⟨_,hempty⟩ | ⟨r,k,hb,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) hempty
    simp [skipSep,skip,hhead] at hh
  · obtain ⟨hcr,hstack⟩ := replay_native_bracket hb hcl rfl hp hn
    have hi := prefix_input (.step path hn)
    have hs' := L4YAML.Tests.Guards.OwedHere.surf_of_corr hi hcr
    exact ⟨r,col,by rw [hs'],hstack ▸ hrest⟩

#print axioms tape_cut_bracket_step
end L4YAML.Tests.Guards.GrammarTapeBracketCut
