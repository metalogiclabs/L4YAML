import GrammarTapeNext
import GrammarActualStops
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Tests.Guards.GrammarReceiptTape
open L4YAML.Tests.Guards.GrammarTapeEof
open L4YAML.Tests.Guards.GrammarTapeNext
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeSingle

/-- The lexical end of a double quote is independent of grammar indentation and
context. Unlike a single quote, no follow-set premise is needed. -/
lemma sq_cross_context {n₁ n₂ : Nat} {c₁ c₂ : YamlContext} {s a b : SurfPos}
    (h1 : SCSingleQuoted n₁ c₁ s a) (h2 : SCSingleQuoted n₂ c₂ s b)
    (ha : NotQuote a) (hb : NotQuote b) : a = b := by
  obtain ⟨rest,col,rfl⟩ : ∃ rest col, s = ⟨'\'' :: rest,col⟩ := by
    cases h1 with
    | mk _ _ _ hl _ _ => cases hl; exact ⟨_,_,rfl⟩
  rw [sq_end h1 ha,sq_end h2 hb]

lemma dispatch_single_receipt {s t : ScannerState} {q r : SurfPos} {n c}
    (h : SCSingleQuoted n c q r) (hm : NotQuote r) (hc : ScannerSurfCorr s q)
    (hpk : s.peek? = some '\'') (hd : scanNextToken_dispatchContent s '\'' = .ok t) :
    ScannerSurfCorr t r ∧ t.flowStack = s.flowStack := by
  have hstack := L4YAML.Proofs.ScannerFlowStack.dispatchContent_preserves_flowStack s '\'' t hd
  unfold scanNextToken_dispatchContent at hd
  simp only [bind, Except.bind, pure, Except.pure] at hd
  simp at hd
  split at hd
  · cases hd
  · rename_i u hu
    obtain ⟨r',hder,_,hc'⟩ := scanSingleQuoted_prod s q hc hpk hu
    have hn := L4YAML.Tests.Guards.GrammarActualStops.notQuote_of_native hc'
      (L4YAML.Tests.Guards.GrammarActualStops.single_scan_not_quote hu)
    have he := sq_cross_context h hder hm hn
    subst r'
    split at hd <;> simp at hd <;> subst t
    all_goals exact ⟨⟨hc'.1,hc'.2,hc'.3,hc'.4,hc'.5,hc'.6⟩,hstack⟩
/-- A single-quoted token in a grammar tape advances the exact native cursor to
the original grammar's end, without changing the flow stack. -/
theorem replay_single_cut {i : String} {s p t : ScannerState} {q r : SurfPos} {col n c}
    (path : ScanPrefix i s)
    (hn : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,'\'')))
    (hc : ScannerSurfCorr p q) (hder : SCSingleQuoted n c q r) (hm : NotQuote r)
    (hrest : Tape r ⟨[],col⟩ s.flowStack.toList.reverse [])
    (hd : scanNextToken_dispatchContent (adOf p) '\'' = .ok t) : TapeCut i t := by
  have hc' : ScannerSurfCorr (adOf p) q := by unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hpk : (adOf p).peek? = some '\'' := by
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '\'' hp
    unfold adOf; split <;> exact hpk
  obtain ⟨hr,hs⟩ := dispatch_single_receipt hder hm hc' hpk hd
  have he : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
  rw [he, L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp] at hs
  refine ⟨r,col, ?_,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hn)) hr]
  · rwa [hs]

#print axioms replay_single_cut

lemma neutral_seek_single {s m q : SurfPos} (h : Neutral s m)
    (hq : skipSep s = q) (hch : q.chars.head? = some '\'') :
    skipSep m = q ∨ ∃ n c, SCSingleQuoted n c q m ∧ NotQuote m := by
  have he : (skipSep s).chars.head? = some '\'' := hq ▸ hch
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
  | directive h => cases h <;> simp [skipSep,skip] at he
  | docStart h => cases h <;> simp [skipSep,skip] at he
  | docEnd h => cases h <;> simp [skipSep,skip] at he
  | quotedSingle h hs =>
    have heq := skipSep_stop (contentHead_sepStop (sq_contentHead h))
    rw [heq] at hq
    subst q
    exact .inr ⟨_,_,h,hs⟩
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

lemma fragment_seek_single {s m q : SurfPos} {a b : List Bool}
    (h : Fragment s m a b) (hq : skipSep s = q) (hch : q.chars.head? = some '\'') :
    a = b ∧ (skipSep m = q ∨ ∃ n c, SCSingleQuoted n c q m ∧ NotQuote m) := by
  have he : (skipSep s).chars.head? = some '\'' := hq ▸ hch
  cases h with
  | neutral h => exact ⟨rfl,neutral_seek_single h hq hch⟩
  | seqOpen h => cases h; simp [skipSep,skip] at he
  | seqClose h => cases h; simp [skipSep,skip] at he
  | mapOpen h => cases h; simp [skipSep,skip] at he
  | mapClose h => cases h; simp [skipSep,skip] at he

lemma tape_seek_single {s f q : SurfPos} {a b : List Bool} (h : Tape s f a b)
    (hq : skipSep s = q) (hch : q.chars.head? = some '\'') :
    (a = b ∧ skipSep f = q) ∨ ∃ r n c, SCSingleQuoted n c q r ∧ NotQuote r ∧ Tape r f a b := by
  induction h with
  | nil => exact .inl ⟨rfl,hq⟩
  | atom h =>
    obtain ⟨rfl,hh⟩ := fragment_seek_single h hq hch
    rcases hh with hq2 | ⟨n,c,hd,hs⟩
    · exact .inl ⟨rfl,hq2⟩
    · exact .inr ⟨_,n,c,hd,hs,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 hq with ⟨rfl,hm⟩ | ⟨r,n,c,hd,hs,ht⟩
    · exact ih2 hm
    · exact .inr ⟨r,n,c,hd,hs,.append ht hr⟩

lemma native_single_dispatch {s p t : ScannerState}
    (hp : scanNextToken_preprocess s = .ok (some (p,'\'')))
    (hn : scanNextToken s = .ok (some t)) : scanNextToken_dispatchContent (adOf p) '\'' = .ok t := by
  obtain ⟨pp,c,hpp,hh⟩ := step_kind hn
  rw [hp] at hpp
  obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (Option.some.inj (Except.ok.inj hpp)))
  rcases hh with ⟨h,_,_,_⟩ | hm | ⟨_,hf⟩ | ⟨hg,hi⟩ | ⟨hg,_,hc⟩
  · cases h
  · have hzero : p.peekAt? 0 = p.peek? := rfl
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '\'' hp
    simp [MarkerStep,atDocumentStart,atDocumentEnd,hzero,hpk] at hm
  · have h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hf
    simp [bind, Except.bind, pure, Except.pure] at h
  · exact ((IndicatorStep.char hi).elim (fun h => by rcases h <;> contradiction) (fun h => by rcases h <;> contradiction))
  · exact hc.2.2

theorem tape_cut_single_step {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (ht : TapeCut i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,'\'')))
    (hn : scanNextToken s = .ok (some t)) : TapeCut i t := by
  obtain ⟨q,col,hq,ht⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '\'' hp
  have hhead := (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcl).symm.trans hpk
  have hstop : skipSep landing = landing := by
    obtain ⟨chars,k⟩ := landing
    cases chars with
    | nil => cases hhead
    | cons x r => simp at hhead; subst x; simp [skipSep,skip]
  have hland : skipSep q = landing := by
    rw [hq,surf_of_corr (prefix_input path) hs,hskip,hstop]
  rcases tape_seek_single ht hland hhead with ⟨_,he⟩ | ⟨r,n,c,hd,hs,hrest⟩
  · have hh := congrArg (fun v : SurfPos => v.chars.head?) he
    simp [skipSep,skip,hhead] at hh
  · exact replay_single_cut path hn hp hcl hd hs hrest (native_single_dispatch hp hn)

#print axioms tape_cut_single_step
end L4YAML.Tests.Guards.GrammarTapeSingle
