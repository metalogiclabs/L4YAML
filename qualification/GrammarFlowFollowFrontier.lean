import GrammarPlainGuardReplay
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarPlainGuardReplay
open L4YAML.Tests.Guards.GrammarFlowFollowTape (FlowGuard)
open L4YAML.Tests.Guards.GrammarTapeBracketCut (IsBracket)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarFlowFollowFrontier

lemma colon_candidate {s t : ScannerState}
    (h : scanNextToken_dispatchBlockIndicators s ':' = .ok (some t)) :
    isValueCandidate s = true := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  simp at h
  split at h
  · assumption
  · cases h

lemma colon_candidate_block_blank {s : ScannerState} (h : isValueCandidate s = true)
    (hf : s.inFlow = false) : (s.peekAt? 1).all isBlankBool = true := by
  unfold isValueCandidate at h
  simp [hf] at h
  cases hpk : s.peekAt? 1 <;> simp_all

lemma flow_stack_nonempty {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : (adOf p).inFlow = true) : (!s.flowStack.toList.reverse.isEmpty) = true := by
  have hl : (adOf p).flowLevel = s.flowLevel := by
    unfold adOf
    split <;> exact L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hp
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1.1
  unfold ScannerState.inFlow at hf
  rw [hl,hsync] at hf
  cases hs : s.flowStack.toList.reverse with
  | nil =>
    have hlen := congrArg List.length hs
    simp at hlen
    simp [hlen] at hf
  | cons x xs => rfl

/-- Only the scanner's exceptional adjacent-JSON-key colon path remains.
A non-flow colon must have blank/EOF; an ordinary flow colon may also
use a flow delimiter. Both are proved, rather than assumed. -/
def AdjacentColonTransport : Prop := ∀ i s p t, Member i → ScanPrefix i s →
    TapeCut FlowGuard i s → scanNextToken_preprocess s = .ok (some (p,':')) →
    scanNextToken s = .ok (some t) → BlockGate p ':' → IndicatorStep p t ':' →
    (adOf p).inFlow = true → ((adOf p).peekAt? 1).all isBlankBool = false →
    ((adOf p).peekAt? 1).any isFlowIndicatorBool = false → TapeCut FlowGuard i t

theorem colon_from_adjacent (H : AdjacentColonTransport) {i : String} {s p t : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (ht : TapeCut FlowGuard i s)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hn : scanNextToken s = .ok (some t)) (hg : BlockGate p ':') (hi : IndicatorStep p t ':') :
    TapeCut FlowGuard i t := by
  have hc := colon_candidate hi.2
  by_cases hb : ((adOf p).peekAt? 1).all isBlankBool = true
  · exact tape_cut_colon_blank_step path ht hp hn hi.2 hb
  cases hf : (adOf p).inFlow
  · exact (hb (colon_candidate_block_blank hc hf)).elim
  · by_cases hflow : ((adOf p).peekAt? 1).any isFlowIndicatorBool = true
    · exact tape_cut_colon_flow_step path ht hp hn hi.2 hflow (flow_stack_nonempty path hp hf)
    · exact H i s p t hm path ht hp hn hg hi hf (Bool.eq_false_iff.mpr hb) (Bool.eq_false_iff.mpr hflow)

def ScalarTransport : Prop := ∀ i s p t c, Member i → ScanPrefix i s →
    TapeCut FlowGuard i s → scanNextToken_preprocess s = .ok (some (p,c)) →
    scanNextToken s = .ok (some t) → BlockGate p c →
    scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none →
    ContentStep p t c → c ≠ '"' → c ≠ '\'' → c ≠ '&' → c ≠ '*' → c ≠ '!' → TapeCut FlowGuard i t

theorem context_prefix (C : AdjacentColonTransport) (S : ScalarTransport)
    {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s) : TapeCut FlowGuard i s := by
  induction path with
  | seed => exact tape_cut_seed hm.1
  | step path hn ih =>
    obtain ⟨p,c,hp,hstep⟩ := step_kind hn
    by_cases hb : IsBracket c
    · exact tape_cut_bracket_step path ih hp hn hb
    by_cases hd : c = '"'
    · subst c; exact tape_cut_double_step path ih hp hn
    by_cases hs : c = '\''
    · subst c; exact tape_cut_single_step path ih hp hn
    by_cases ha : c = '&'
    · subst c; exact tape_cut_anchor_step path ih hp hn
    by_cases hx : c = '*'
    · subst c; exact tape_cut_alias_step path ih hp hn
    by_cases htag : c = '!'
    · subst c; exact tape_cut_tag_step path ih hp hn
    by_cases hcomma : c = ','
    · subst c; exact tape_cut_comma_step path ih hp hn
    rcases hstep with ⟨rfl,_,_,hdir⟩ | hmk | ⟨_,hflow⟩ | ⟨hg,hi⟩ | ⟨hg,hnone,hcontent⟩
    · exact tape_cut_directive_step path ih hp hn hdir
    · exact marker_tape hm.1 path hn hp hmk
    · exact (L4YAML.Tests.Guards.GrammarTapeCoreFrontier.flow_dispatch_chars hflow).elim
        (fun h => (hb h).elim) (fun h => (hcomma h).elim)
    · rcases IndicatorStep.char hi with rfl | rfl | rfl
      · exact tape_cut_dash_step path ih hp hn hi.2
      · exact tape_cut_question_step path ih hp hn hi.2
      · exact colon_from_adjacent C hm path ih hp hn hg hi
    · exact S i _ p _ c hm path ih hp hn hg hnone hcontent hd hs ha hx htag

theorem leaf33_context_frontier (C : AdjacentColonTransport) (S : ScalarTransport) :
    L4YAML.Tests.Guards.IffGapCensus.ScansAt 33 :=
  L4YAML.Tests.Guards.GrammarTapeEof.leaf33_from_tape
    (fun _ _ hm path _ _ => cut_erase (context_prefix C S hm path))

#print axioms leaf33_context_frontier
end L4YAML.Tests.Guards.GrammarFlowFollowFrontier
