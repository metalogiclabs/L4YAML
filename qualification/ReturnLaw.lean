import GrammarTapeCoreFrontier
import GrammarFlowFollowFrontier
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarTapeBracketCut (IsBracket)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.ReturnLaw

/- §7.7 → scans.33 → last outer opener. The two positive rows of the
   discovered decision table are masks 1 and 10. -/
def Reset (d : Nat) (c : Char) : Prop :=
  (d = 0 ∧ c ≠ '[' ∧ c ≠ '{') ∨ (d = 1 ∧ (c = ']' ∨ c = '}'))

lemma flow_return {s t : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some t)) :
    t.flowLevel = 0 ↔ Reset s.flowLevel c := by
  have hc := GrammarTapeCoreFrontier.flow_dispatch_chars h
  have hg := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind,Except.bind,pure,Except.pure] at hg
  rcases hc with (rfl|rfl|rfl|rfl)|rfl
  · simp at hg
    subst t
    simp [Reset,scanFlowSequenceStart,L4YAML.Proofs.ScannerFlowCollection.advance_preserves_flowLevel,
      L4YAML.Proofs.ScannerFlowCollection.emit_preserves_flowLevel]
  · have hp : s.flowLevel > 0 := Nat.pos_of_ne_zero (fun hz => by
      rcases flow_dispatch_bracket h hz with h|h <;> cases h)
    have he : t = scanFlowSequenceEnd s := by
      simp at hg
      repeat' split at hg
      all_goals simp_all
    rw [he,L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos s hp]
    simp [Reset]; omega
  · simp at hg
    subst t
    simp [Reset,scanFlowMappingStart,L4YAML.Proofs.ScannerFlowCollection.advance_preserves_flowLevel,
      L4YAML.Proofs.ScannerFlowCollection.emit_preserves_flowLevel]
  · have hp : s.flowLevel > 0 := Nat.pos_of_ne_zero (fun hz => by
      rcases flow_dispatch_bracket h hz with h|h <;> cases h)
    have he : t = scanFlowMappingEnd s := by
      simp at hg
      repeat' split at hg
      all_goals simp_all
    rw [he,L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos s hp]
    simp [Reset]; omega
  · simp at hg
    split at hg
    · cases hg
    · split at hg
      · cases hg
      · rename_i u hu
        simp at hg
        subst t
        rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowEntry_preserves_flowLevel s u hu]
        simp [Reset]

lemma return_law {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hn : scanNextToken s = .ok (some t)) :
    t.flowLevel = 0 ↔ Reset s.flowLevel c := by
  have hlev := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hp
  have ha : (adOf p).flowLevel = s.flowLevel := by unfold adOf; split <;> exact hlev
  by_cases hb : IsBracket c
  · rw [←ha]; exact flow_return (native_bracket_dispatch hn hp hb)
  have hz : Reset s.flowLevel c ↔ s.flowLevel = 0 := by
    unfold Reset
    unfold IsBracket at hb
    grind
  rw [hz]
  obtain ⟨pp,c',hpp,hh⟩ := step_kind hn
  rw [hp] at hpp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpp))
  rcases hh with ⟨_,_,_,hd⟩ | (⟨_,rfl⟩|⟨_,hd⟩) | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
  · rw [scanDirective_preserves_flowLevel p t hd,hlev]
  · rw [scanDocumentStart_preserves_flowLevel,hlev]
  · rw [scanDocumentEnd_preserves_flowLevel p t hd,hlev]
  · rw [flow_return hf,ha,hz]
  · rw [dispatchBlockIndicators_preserves_flowLevel (adOf p) c t hi.2,ha]
  · rw [dispatchContent_preserves_flowLevel (adOf p) c t hc.2.2,ha]

#print axioms return_law
end L4YAML.Tests.Guards.ReturnLaw
