import GrammarIndicatorReceipt
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.NodeProduction
open L4YAML.Tests.Guards.GrammarReceiptTape
open L4YAML.Tests.Guards.GrammarTapeEof
open L4YAML.Tests.Guards.GrammarTapeNext
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeDash


open L4YAML.Proofs.StructureProduction

lemma neutral_seek_dash {s m q : SurfPos} (h : Neutral s m)
    (hq : skipSep s = q) (hch : q.chars.head? = some '-') (hblank : q.chars[1]?.all isBlankBool = true) :
    skipSep m = q ∨ GLit '-' q m := by
  have he : (skipSep s).chars.head? = some '-' := hq ▸ hch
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
  | plain h =>
    rw [skipSep_stop (contentHead_sepStop (plain_contentHead h))] at he
    obtain ⟨_,hf,_⟩ := plain_steps h
    cases hf with
    | nonIndicator ch rest col _ hi =>
      simp at he; subst ch
      exact (hi (by decide)).elim
    | dashSafe next rest col hs =>
      have hq' : skipSep ⟨'-' :: next :: rest,col⟩ = ⟨'-' :: next :: rest,col⟩ := by simp [skipSep,skip]
      rw [hq'] at hq; subst q
      simp at hblank
      exact (L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hblank (plainSafe_nsChar hs)).elim
    | colonSafe _ _ _ _ => simp at he
    | questionSafe _ _ _ _ => simp at he
  | directive h => cases h <;> simp [skipSep,skip] at he
  | docStart h => cases h; simp [skipSep,skip] at hq; subst q; simp [isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] at hblank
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
  | question h => cases h; simp [skipSep,skip] at he
  | colon h => cases h; simp [skipSep,skip] at he
  | comma h => cases h; simp [skipSep,skip] at he
  | dash h =>
    have hs : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [hs] at hq
    subst q
    exact .inr h

lemma fragment_seek_dash {s m q : SurfPos} {a b : List Bool}
    (h : Fragment s m a b) (hq : skipSep s = q) (hch : q.chars.head? = some '-') (hblank : q.chars[1]?.all isBlankBool = true) :
    a = b ∧ (skipSep m = q ∨ GLit '-' q m) := by
  have he : (skipSep s).chars.head? = some '-' := hq ▸ hch
  cases h with
  | neutral h => exact ⟨rfl,neutral_seek_dash h hq hch hblank⟩
  | seqOpen h => cases h; simp [skipSep,skip] at he
  | seqClose h => cases h; simp [skipSep,skip] at he
  | mapOpen h => cases h; simp [skipSep,skip] at he
  | mapClose h => cases h; simp [skipSep,skip] at he

lemma tape_seek_dash {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '-') (hblank : q.chars[1]?.all isBlankBool = true) :
    (a = b ∧ skipSep f = q) ∨ ∃ r, GLit '-' q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := fragment_seek_dash h hq hch hblank
    rcases hh with hq2 | hd
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,hd,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,hd,.append ht hr⟩



theorem tape_cut_dash_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'-')))
    (hn : scanNextToken s = .ok (some t))
    (hd : scanNextToken_dispatchBlockIndicators (adOf p) '-' = .ok (some t)) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '-' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  have hc' : ScannerSurfCorr (adOf p) landing := by unfold adOf; split <;> exact ⟨hcl.1,hcl.2,hcl.3,hcl.4,hcl.5,hcl.6⟩
  have hpk' : (adOf p).peek? = some '-' := by unfold adOf; split <;> exact hpk
  obtain ⟨r,hl,hr,hblank⟩ := L4YAML.Tests.Guards.GrammarIndicatorReceipt.dash_native_receipt hc' hpk' hd
  rcases tape_seek_dash ht hland hhead hblank with ⟨_,he⟩ | ⟨r',hder,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · have eq := glit_det hl hder
    subst r'
    have hstack := L4YAML.Proofs.ScannerFlowStack.dispatchBlockIndicators_preserves_flowStack (adOf p) '-' t hd
    have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
    rw [he,L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hstack
    exact ⟨r,col,by rw [surf_of_corr (prefix_input (.step path hn)) hr],by rwa [hstack]⟩
#print axioms tape_cut_dash_step
end L4YAML.Tests.Guards.GrammarTapeDash
