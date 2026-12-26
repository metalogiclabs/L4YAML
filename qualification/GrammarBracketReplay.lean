import GrammarReceiptTape
import FlowEofLeaf
import L4YAML.Proofs.Production.Acceptance.FlowIndicators
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.ScannerFlowCollection
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarReceiptTape
namespace L4YAML.Tests.Guards.GrammarBracketReplay

/-- A structural receipt is labelled by its precise dispatch character. -/
inductive Bracket : Char → SurfPos → SurfPos → List Bool → List Bool → Prop where
  | openSeq {s m stack} : GLit '[' s m → Bracket '[' s m stack (true :: stack)
  | closeSeq {s m stack} : GLit ']' s m → Bracket ']' s m (true :: stack) stack
  | openMap {s m stack} : GLit '{' s m → Bracket '{' s m stack (false :: stack)
  | closeMap {s m stack} : GLit '}' s m → Bracket '}' s m (false :: stack) stack

def agrees (s : ScannerState) (stack : List Bool) : Prop :=
  s.flowStack.toList.reverse = stack

lemma agreesSize {s : ScannerState} {stack : List Bool} (hs : agrees s stack) (hf : FlowSync s) :
    s.flowLevel = stack.length := by
  rw [hf.1, ← hs]
  simp

lemma agrees_top {s : ScannerState} {k : Bool} {stack : List Bool} (hs : agrees s (k :: stack)) :
    s.flowStack.back? = some k := by
  have hh := congrArg List.reverse hs
  simp [agrees] at hh
  rw [← Array.getLast?_toList, hh]
  simp

lemma agrees_pop {s : ScannerState} {k : Bool} {stack : List Bool} (hs : agrees s (k :: stack)) :
    s.flowStack.pop.toList.reverse = stack := by
  have hh := congrArg List.reverse hs
  simp [agrees] at hh
  rw [Array.toList_pop, hh]
  simp

/-- No invented scanner state; each actual successful bracket dispatch consumes
the precise grammar position and effects its typed stack transition. -/
theorem replay_bracket {c : Char} {q r : SurfPos} {a b : List Bool} {s t : ScannerState}
    (h : Bracket c q r a b) (hc : ScannerSurfCorr s q) (hs : agrees s a)
    (hd : scanNextToken_dispatchFlowIndicators s c = .ok (some t)) :
    ScannerSurfCorr t r ∧ agrees t b := by
  cases h with
  | openSeq hl =>
    have he : t = scanFlowSequenceStart s := by
      have hd := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hd
      simp only [bind, Except.bind, pure, Except.pure] at hd
      simp at hd
      exact hd.symm
    subst t
    refine ⟨(scanFlowSequenceStart_accepts s hc hl).1, ?_⟩
    unfold agrees at *
    rw [scanFlowSequenceStart_pushes_true]
    simp [hs]
  | closeSeq hl =>
    have he : t = scanFlowSequenceEnd s := by
      have hd := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hd
      simp only [bind, Except.bind, pure, Except.pure] at hd
      simp at hd
      repeat' split at hd
      all_goals simp_all
    subst t
    refine ⟨(scanFlowSequenceEnd_accepts s hc hl).1, ?_⟩
    unfold agrees
    rw [scanFlowSequenceEnd_pops]
    exact agrees_pop hs
  | openMap hl =>
    have he : t = scanFlowMappingStart s := by
      have hd := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hd
      simp only [bind, Except.bind, pure, Except.pure] at hd
      simp at hd
      exact hd.symm
    subst t
    refine ⟨(scanFlowMappingStart_accepts s hc hl).1, ?_⟩
    unfold agrees at *
    rw [scanFlowMappingStart_pushes_false]
    simp [hs]
  | closeMap hl =>
    have he : t = scanFlowMappingEnd s := by
      have hd := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hd
      simp only [bind, Except.bind, pure, Except.pure] at hd
      simp at hd
      repeat' split at hd
      all_goals simp_all
    subst t
    refine ⟨(scanFlowMappingEnd_accepts s hc hl).1, ?_⟩
    unfold agrees
    rw [scanFlowMappingEnd_pops]
    exact agrees_pop hs

#print axioms replay_bracket

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf

lemma bracket_ch {c q r a b} (h : Bracket c q r a b) :
    c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' := by
  cases h <;> simp

lemma bracket_dispatch_not_none {p : ScannerState} {c : Char}
    (hc : c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}') :
    scanNextToken_dispatchFlowIndicators p c ≠ .ok none := by
  intro h
  have h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [bind, Except.bind, pure, Except.pure] at h <;>
    simp at h
  all_goals repeat' split at h
  all_goals simp_all

lemma marker_not_bracket {p t : ScannerState} {c : Char}
    (hc : c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}') (hp : p.peek? = some c) :
    ¬ MarkerStep p t := by
  have hzero : p.peekAt? 0 = p.peek? := rfl
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp [MarkerStep,atDocumentStart,atDocumentEnd,hzero,hp]

/-- If a successful scanner step lands at a bracket, it reaches the flow
dispatcher, not a document-marker or content arm. -/
lemma native_bracket_dispatch {s p t : ScannerState} {c : Char}
    (h : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}') :
    scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some t) := by
  obtain ⟨pp,c',hpp,hh⟩ := step_kind h
  rw [hp] at hpp
  obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (Option.some.inj (Except.ok.inj hpp)))
  rcases hh with ⟨h,_,_,_⟩ | hm | ⟨_,hf⟩ | ⟨hg,_⟩ | ⟨hg,_,_⟩
  · rcases hc with rfl | rfl | rfl | rfl <;> cases h
  · exact (marker_not_bracket hc (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp) hm).elim
  · exact hf
  · exact (bracket_dispatch_not_none hc hg.2).elim
  · exact (bracket_dispatch_not_none hc hg.2).elim

lemma replay_native_bracket {s p t : ScannerState} {q r : SurfPos} {a b : List Bool} {c : Char}
    (h : Bracket c q r a b) (hc : ScannerSurfCorr p q) (hs : agrees s a)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hn : scanNextToken s = .ok (some t)) : ScannerSurfCorr t r ∧ agrees t b := by
  have hd := native_bracket_dispatch hn hp (bracket_ch h)
  have hcp : ScannerSurfCorr (adOf p) q := by unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have has : agrees (adOf p) a := by
    unfold agrees at *
    have hsame : (adOf p).flowStack = p.flowStack := by unfold adOf; split <;> rfl
    rw [hsame,L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack s p c hp]
    exact hs
  exact replay_bracket h hcp has hd

#print axioms replay_native_bracket
end L4YAML.Tests.Guards.GrammarBracketReplay
