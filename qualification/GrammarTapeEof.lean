import GrammarReceiptTape
import GrammarBracketReplay
import RefusalEndReceipt
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarReceiptTape
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.RefusalFlowEnd
open L4YAML.Tests.Guards.RefusalEndReceipt
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.GrammarTapeEof

lemma content_not_exhausted {c : YamlContext} {p : SurfPos} (h : ContentHead c p) : ¬ Exhausted p := by
  intro he
  unfold Exhausted at he
  rw [skipSep_stop (contentHead_sepStop h)] at he
  obtain ⟨ch,r,k,rfl,_⟩ := contentHead_facts h
  simp at he

lemma neutral_idle {s m : SurfPos} (h : Neutral s m) (he : Exhausted s) : Exhausted m := by
  unfold Exhausted at *
  cases h with
  | sep h => rw [← sep_skip h]; exact he
  | inlineSep h => rw [← sepInLine_skip h]; exact he
  | indent h => rw [← sindent_skip h]; exact he
  | comments h => rw [← sslComments_skip h]; exact he
  | lineComment h => rw [← slComment_skip h]; exact he
  | docPrefix h =>
    cases h with
    | comments _ _ h => rw [← gstar_slComment_skip h]; exact he
    | bom _ _ _ _ => simp [skipSep,skip] at he
  | directive h => cases h <;> simp [skipSep,skip] at he
  | docStart h => cases h <;> simp [skipSep,skip] at he
  | docEnd h => cases h <;> simp [skipSep,skip] at he
  | emptyNode h => cases h; exact he
  | plain h => exact (content_not_exhausted (plain_contentHead h) he).elim
  | quotedSingle h _ => exact (content_not_exhausted (sq_contentHead h) he).elim
  | quotedDouble h => exact (content_not_exhausted (dq_contentHead h) he).elim
  | literal h _ => cases h <;> simp [skipSep,skip] at he
  | folded h _ => cases h <;> simp [skipSep,skip] at he
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip] at he
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip] at he
  | alias h => obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip] at he
  | dash h => cases h <;> simp [skipSep,skip] at he
  | question h => cases h <;> simp [skipSep,skip] at he
  | colon h => cases h <;> simp [skipSep,skip] at he
  | comma h => cases h <;> simp [skipSep,skip] at he

lemma fragment_idle {s m a b} (h : Fragment s m a b) (he : Exhausted s) : Exhausted m ∧ a = b := by
  cases h with
  | neutral hn => exact ⟨neutral_idle hn he,rfl⟩
  | seqOpen h => cases h; simp [Exhausted,skipSep,skip] at he
  | seqClose h => cases h; simp [Exhausted,skipSep,skip] at he
  | mapOpen h => cases h; simp [Exhausted,skipSep,skip] at he
  | mapClose h => cases h; simp [Exhausted,skipSep,skip] at he

/-- An exhausted grammar tape cannot pop or push any structural frame.
This does not depend on the refuted Owed/Cursor representation. -/
theorem tape_idle {s m a b} (h : Tape s m a b) (he : Exhausted s) : Exhausted m ∧ a = b := by
  induction h with
  | nil => exact ⟨he,rfl⟩
  | atom h => exact fragment_idle h he
  | append _ _ ih1 ih2 =>
    obtain ⟨h1,hab⟩ := ih1 he
    obtain ⟨h2,hbc⟩ := ih2 h1
    exact ⟨h2,hab.trans hbc⟩

/-- Preserve the grammar cut modulo the exact separator landing. This handles
a scanner-consumed separating space without inventing grammar characters. -/
def TapeCut (i : String) (s : ScannerState) : Prop :=
  ∃ q col, skipSep q = skipSep (surf i s) ∧
    Tape q ⟨[], col⟩ s.flowStack.toList.reverse []

lemma tape_cut_at_eof_closed {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (h : scanNextToken s = .ok none) (ht : TapeCut i s) : s.flowLevel = 0 := by
  obtain ⟨q,k,he,ht⟩ := ht
  have hx : Exhausted q := by unfold Exhausted; rw [he]; exact exhausted_of_scan_none path h
  have hs := (tape_idle ht hx).2
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  exact agreesSize hs hsync

/-- The exact original leaf is now reduced to a member's grammar tape cut, not
the old Owed cursor. Only actual EOF states with positive depth need the cut. -/
def MemberEofTape : Prop := ∀ i s, Member i → ScanPrefix i s →
    scanNextToken s = .ok none → s.flowLevel ≠ 0 → TapeCut i s
lemma leaf33_from_tape (H : MemberEofTape) : L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 := by
  intro i e h he hm
  obtain ⟨s,path,h⟩ := refusal_local h
  rcases h with h | ⟨h,hend⟩
  · exact L4YAML.Tests.Guards.FlowEofLeaf.step_no_flow_eof path h he
  · by_cases hf : s.flowLevel = 0
    · exact L4YAML.Tests.Guards.FlowEofLeaf.end_no_flow_eof hend hf he
    · exact hf (tape_cut_at_eof_closed path h (H i s hm path h hf))

#print axioms tape_idle
#print axioms leaf33_from_tape
end L4YAML.Tests.Guards.GrammarTapeEof
