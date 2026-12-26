import GrammarTapeNext
import L4YAML.Proofs.Serialization.TraceOf.DocBridge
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
namespace L4YAML.Tests.Guards.GrammarTapeDirective



lemma line_tail {r : SurfPos}
    (h : r.chars = [] ∨ ∃ x xs, r.chars = x :: xs ∧ isLineBreakBool x = true) :
    ∃ m, SSLComments r m := by
  obtain ⟨cs,col⟩ := r
  rcases h with h | ⟨x,xs,h,hx⟩
  · change cs = [] at h; subst cs
    exact ⟨_,.withComment _ _ _ (.noSep _ _ (.eof _)) (.nil _)⟩
  · change cs = x :: xs at h; subst cs
    have he : x = '\n' ∨ x = '\r' := by simpa [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] using hx
    rcases he with rfl | rfl
    · exact ⟨_,.withComment _ _ _ (.noSep _ _ (.break _ _ (.lf _ _))) (.nil _)⟩
    · cases xs with
      | nil => exact ⟨_,.withComment _ _ _ (.noSep _ _ (.break _ _ (.cr _ _))) (.nil _)⟩
      | cons y ys =>
        by_cases hy : y = '\n'
        · subst y
          exact ⟨_,.withComment _ _ _ (.noSep _ _ (.break _ _ (.crLf _ _))) (.nil _)⟩
        · exact ⟨_,.withComment _ _ _ (.noSep _ _ (.break _ _ (.cr _ _))) (.nil _)⟩

lemma directive_receipt {s t : ScannerState} {q r : SurfPos}
    (h : SLDirective q r) (hc : ScannerSurfCorr s q)
    (hpk : s.peek? = some '%') (hd : scanDirective s = .ok t) :
    ∃ m, ScannerSurfCorr t m ∧ skipSep m = skipSep r := by
  obtain ⟨m,hs,hcm,htail,_⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDirective_trace s q hc hpk t hd
  obtain ⟨f,hf⟩ := line_tail htail
  have hd' := L4YAML.Proofs.StreamAccum.scannedDirective_toSL hs htail hf
  exact ⟨m,hcm,(sslComments_skip hf).trans ((directive_end hd').trans (directive_end h).symm)⟩
lemma neutral_seek_directive {s m q : SurfPos} (h : Neutral s m)
    (hq : skipSep s = q) (hch : q.chars.head? = some '%') :
    skipSep m = q ∨ SLDirective q m := by
  have he : (skipSep s).chars.head? = some '%' := hq ▸ hch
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
    | dashSafe _ _ _ _ => simp at he
    | colonSafe _ _ _ _ => simp at he
    | questionSafe _ _ _ _ => simp at he
  | directive h =>
    obtain ⟨x,rest,k,rfl,hx⟩ := directive_head h
    subst x
    have hs : skipSep ⟨'%' :: rest,k⟩ = ⟨'%' :: rest,k⟩ := by simp [skipSep,skip]
    rw [hs] at hq
    subst q
    exact .inr h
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
  | colon h => cases h; simp [skipSep,skip] at he
  | comma h => cases h; simp [skipSep,skip] at he

lemma fragment_seek_directive {s m q : SurfPos} {a b : List Bool}
    (h : Fragment s m a b) (hq : skipSep s = q) (hch : q.chars.head? = some '%') :
    a = b ∧ (skipSep m = q ∨ SLDirective q m) := by
  have he : (skipSep s).chars.head? = some '%' := hq ▸ hch
  cases h with
  | neutral h => exact ⟨rfl,neutral_seek_directive h hq hch⟩
  | seqOpen h => cases h; simp [skipSep,skip] at he
  | seqClose h => cases h; simp [skipSep,skip] at he
  | mapOpen h => cases h; simp [skipSep,skip] at he
  | mapClose h => cases h; simp [skipSep,skip] at he

lemma tape_seek_directive {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '%') :
    (a = b ∧ skipSep f = q) ∨ ∃ r, SLDirective q r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := fragment_seek_directive h hq hch
    rcases hh with hq2 | hd
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,hd,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,hd,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,hd,.append ht hr⟩


theorem tape_cut_directive_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'%')))
    (hn : scanNextToken s = .ok (some t)) (hd : scanDirective p = .ok t) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '%' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek_directive ht hland hhead with ⟨_,he⟩ | ⟨r,hder,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · obtain ⟨m,hcm,hend⟩ := directive_receipt hder hcl hpk hd
    have hstack := (L4YAML.Proofs.ScannerFlowStack.scanDirective_preserves_flowStack p t hd).trans
      (L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack s p '%' hp)
    exact ⟨r,col,by rw [surf_of_corr (prefix_input (.step path hn)) hcm]; exact hend.symm,by rwa [hstack]⟩

#print axioms tape_cut_directive_step
end L4YAML.Tests.Guards.GrammarTapeDirective
