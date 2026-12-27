import GrammarTapeBracketCut
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarReceiptTape
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarTapeEof
open L4YAML.Tests.Guards.GrammarTapeBracketCut
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeNext

lemma content_starts {c : YamlContext} {s : SurfPos} (h : ContentHead c s) :
    skipSep s = s ∧ s.chars ≠ [] := by
  refine ⟨skipSep_stop (contentHead_sepStop h),?_⟩
  obtain ⟨ch,r,k,rfl,_⟩ := contentHead_facts h
  simp

/-- Every neutral receipt is either a separator-transparent span, or begins at
the exact next significant character. No speculative lexical split. -/
lemma neutral_next {s m : SurfPos} (h : Neutral s m) :
    skipSep s = skipSep m ∨ (skipSep s = s ∧ s.chars ≠ []) := by
  cases h with
  | sep h => exact .inl (sep_skip h)
  | inlineSep h => exact .inl (sepInLine_skip h)
  | indent h => exact .inl (sindent_skip h)
  | comments h => exact .inl (sslComments_skip h)
  | lineComment h => exact .inl (slComment_skip h)
  | docPrefix h =>
    cases h with
    | comments _ _ h => exact .inl (gstar_slComment_skip h)
    | bom _ _ _ _ => exact .inr (by simp [skipSep,skip])
  | emptyNode h => cases h; exact .inl rfl
  | plain h => exact .inr (content_starts (plain_contentHead h))
  | quotedSingle h _ => exact .inr (content_starts (sq_contentHead h))
  | quotedDouble h => exact .inr (content_starts (dq_contentHead h))
  | directive h => cases h <;> exact .inr (by simp [skipSep,skip])
  | docStart h => cases h <;> exact .inr (by simp [skipSep,skip])
  | docEnd h => cases h <;> exact .inr (by simp [skipSep,skip])
  | literal h _ => cases h <;> exact .inr (by simp [skipSep,skip])
  | folded h _ => cases h <;> exact .inr (by simp [skipSep,skip])
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; exact .inr (by simp [skipSep,skip])
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; exact .inr (by simp [skipSep,skip])
  | alias h => obtain ⟨_,_,rfl⟩ := alias_head h; exact .inr (by simp [skipSep,skip])
  | dash h => cases h; exact .inr (by simp [skipSep,skip])
  | question h => cases h; exact .inr (by simp [skipSep,skip])
  | colon h => cases h; exact .inr (by simp [skipSep,skip])
  | comma h => cases h; exact .inr (by simp [skipSep,skip])

lemma fragment_next {s m a b} (h : Fragment s m a b) :
    (a = b ∧ skipSep s = skipSep m) ∨ (skipSep s = s ∧ s.chars ≠ []) := by
  cases h with
  | neutral h => rcases neutral_next h with h | h; exact .inl ⟨rfl,h⟩; exact .inr h
  | seqOpen h => cases h; exact .inr (by simp [skipSep,skip])
  | seqClose h => cases h; exact .inr (by simp [skipSep,skip])
  | mapOpen h => cases h; exact .inr (by simp [skipSep,skip])
  | mapClose h => cases h; exact .inr (by simp [skipSep,skip])

/-- Generic grammar tape zipper: expose the exact next consuming fragment,
preserving the unspent continuation and its stack. -/
theorem tape_next {s f : SurfPos} {a b : List Bool} (h : Tape s f a b) :
    (a = b ∧ skipSep s = skipSep f) ∨
      ∃ r k, (skipSep s).chars ≠ [] ∧ Fragment (skipSep s) r a k ∧ Tape r f k b := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | atom h =>
    rcases fragment_next h with h0 | ⟨hf,hn⟩
    · exact .inl h0
    · exact .inr ⟨_,_,by rw [hf]; exact hn,by rw [hf]; exact h,.nil⟩
  | append hl hr ih1 ih2 =>
    rcases ih1 with ⟨rfl,hskip⟩ | ⟨r,k,hn,hf,ht⟩
    · rcases ih2 with ⟨rfl,hh⟩ | ⟨r,k,hn,hf,ht⟩
      · exact .inl ⟨rfl,hskip.trans hh⟩
      · rw [← hskip] at hn hf
        exact .inr ⟨r,k,hn,hf,ht⟩
    · exact .inr ⟨r,k,hn,hf,.append ht hr⟩

/-- What a true grammar cut owes when native preprocessing has a significant
landing. The continuation is exact; no old cursor reconstruction is needed. -/
lemma next_of_tape_cut {i : String} {s : ScannerState} (h : TapeCut i s)
    (hn : (skipSep (surf i s)).chars ≠ []) :
    ∃ r col k, Fragment (skipSep (surf i s)) r s.flowStack.toList.reverse k ∧
      Tape r ⟨[],col⟩ k [] := by
  obtain ⟨q,col,hq,ht⟩ := h
  rcases tape_next ht with ⟨_,he⟩ | ⟨r,k,_,hf,hr⟩
  · rw [hq] at he
    have he' := congrArg SurfPos.chars he
    simp [skipSep,skip] at he'
    exact (hn he').elim
  · rw [hq] at hf
    exact ⟨r,col,k,hf,hr⟩

#print axioms tape_next
#print axioms next_of_tape_cut

open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)

lemma chain_tape {flag : Bool} {s m : SurfPos} {ev : List Event} (h : Chain flag s m ev) :
    Balanced s m := by
  induction h with
  | nil => exact fun _ => .nil
  | skip _ _ _ _ _ hc _ ih => exact join (one (.lineComment hc)) ih
  | suffix _ _ _ _ _ _ hs _ ih => exact join (suffixDoc hs) ih
  | explicit _ _ _ _ _ _ hs _ ih => exact join (explicitDoc hs) ih
  | doc _ _ _ _ _ hd _ ih => exact join (anyDoc hd) ih

lemma seed_stack (i : String) : (scanSeed i).flowStack.toList.reverse = [] := by
  unfold scanSeed
  split
  · simp only [ScannerState.consumeBOM, ScannerState.advance]
    repeat' split
    all_goals rfl
  · rfl

/-- Seed closure uses the original grammar's BOM lemma; no arbitrary position
or inferred consumption of a leading mark. -/
theorem tape_cut_seed {i : String} (h : ∃ ev, TraceOf i ev) : TapeCut i (scanSeed i) := by
  obtain ⟨ev,col,htr⟩ := h
  obtain ⟨s₀,hpre,k⟩ := stream_chain htr
  have hch := k (.nil false _)
  have hmark := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  have hbal := join (gstar (fun h => one (.lineComment h)) hmark) (chain_tape hch)
  refine ⟨behindMark i.toList,col,?_ ,?_⟩
  · rw [L4YAML.Tests.Guards.OwedSeedClosure.seed_surf i]
  · rw [seed_stack]
    exact hbal []

#print axioms tape_cut_seed

/-- All structural bracket steps and initial/terminal cases are discharged.
The sole residual transport asks about successful non-bracket native steps. -/
def NeutralTransport : Prop := ∀ i s p t c, Member i → ScanPrefix i s →
    TapeCut i s → scanNextToken_preprocess s = .ok (some (p,c)) →
    scanNextToken s = .ok (some t) → ¬ IsBracket c → TapeCut i t

lemma tape_cut_prefix (H : NeutralTransport) {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) : TapeCut i s := by
  induction path with
  | seed => exact tape_cut_seed hm.1
  | step path hs ih =>
    obtain ⟨p,c,hp,_⟩ := step_kind hs
    by_cases hc : IsBracket c
    · exact tape_cut_bracket_step path ih hp hs hc
    · exact H i _ p _ c hm path ih hp hs hc

theorem leaf33_from_neutral_transport (H : NeutralTransport) :
    L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  leaf33_from_tape (fun _ _ hm path _ _ => tape_cut_prefix H hm path)

#print axioms leaf33_from_neutral_transport
end L4YAML.Tests.Guards.GrammarTapeNext
