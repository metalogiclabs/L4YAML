module
public import Research.FlowBlock.ProofPacket
public meta import Research.FlowBlock.ProofPacket
public meta import L4YAML.Scanner.Scanner
public meta import L4YAML.Proofs.Serialization.TokenEvents
public section
namespace FlowBlockResearch.EndToEndWitness
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TokenEvents
open FlowBlockResearch.Concrete

lemma eofComments_identity {col : Nat} {endPos : SurfPos} (h : SSLComments ⟨[],col⟩ endPos) :
    endPos = ⟨[],col⟩ := by
  have hs := sslComments_suffix h
  have hn : endPos.chars = [] := List.eq_nil_of_suffix_nil hs
  have he := sslComments_skip h
  cases endPos with
  | mk chars c =>
    simp only at hn
    subst chars
    simpa [skipSep, skip] using he.symm

lemma corr5 : ScannerSurfCorr (st 5) (p 6) := by
  refine ⟨?_, by native_decide, by native_decide, ?_, ?_⟩
  · have hin : (st 5).input = input := by native_decide
    have hoff : (st 5).offset = 6 := by native_decide
    rw [hin, hoff]
    exact .at_end 6 (by decide)
  · exact ⟨input.toList, by native_decide, by native_decide⟩
  · intro i hi hp
    have hs : (st 5).indents.size = 2 := by native_decide
    have h1 : ((st 5).indents[1]?).map (·.column) = some 0 := by native_decide
    have hidx : i = 1 := by omega
    subst i
    have ht := Array.getElem?_eq_getElem hi
    rw [ht] at h1
    have hc := Option.some.inj h1
    simp only [Option.map_some] at hc
    omega

lemma depthAfterValue : TDepth0 (p 0) (st 5) := by
  refine ⟨false,p 0,p 6,[],[],[],?_,?_,corr5,nofun⟩
  · exact ⟨.single _ _ _ _ [] [] (.nil _) (.none _) (.nil _), by native_decide⟩
  · refine .pendingContent (p 0) (p 6) (p 6) [] [] ?_ (.nil _)
    intro finish comments
    have he : finish = p 6 := eofComments_identity comments
    subst finish
    exact grammar

@[expose] def B (s : ScannerState) : Prop := s = st 0 ∨ s = st 3 ∨ s = st 4 ∨ s = st 5
@[expose] def BF (s : ScannerState) : Prop := s = st 1 ∨ s = st 2
lemma step0 : scanNextToken (st 0) = .ok (some (st 1)) := by native_decide
lemma step1 : scanNextToken (st 1) = .ok (some (st 2)) := by native_decide
lemma step2 : scanNextToken (st 2) = .ok (some (st 3)) := by native_decide
lemma step3 : scanNextToken (st 3) = .ok (some (st 4)) := by native_decide
lemma step4 : scanNextToken (st 4) = .ok (some (st 5)) := by native_decide
lemma step5 : scanNextToken (st 5) = .ok none := by native_decide
lemma level1 : (st 1).flowLevel = 1 := by native_decide
lemma level2 : (st 2).flowLevel = 1 := by native_decide
lemma level3 : (st 3).flowLevel = 0 := by native_decide
lemma level4 : (st 4).flowLevel = 0 := by native_decide
lemma level5 : (st 5).flowLevel = 0 := by native_decide

/-- The full existing gap is inhabited on this input. The invariant is explicitly
finite: it is a proof witness for the six actual states, not a universal block B. -/
lemma gap : ScanTraceGap B BF input where
  seed := .inl rfl
  block := by
    intro sc out hok _ hout h
    rcases h.2 with rfl | rfl | rfl | rfl
    · rw [step0] at hok; cases hok
      have := level1; omega
    · rw [step3] at hok; cases hok
      exact ⟨depthAfterColon, .inr (.inr (.inl rfl))⟩
    · rw [step4] at hok; cases hok
      exact ⟨depthAfterValue, .inr (.inr (.inr rfl))⟩
    · rw [step5] at hok; cases hok
  flowOpen := by
    intro sc out hok _ hout h
    rcases h.2 with rfl | rfl | rfl | rfl
    · rw [step0] at hok; cases hok
      refine ⟨.inl ?_, .inl rfl⟩
      intro prep c hpre
      exact OwnerWitness.P159.W.seed_openFacts input prep c
        (OwnerWitness.P159.W.seedGo_spec (by native_decide) prep c hpre)
    · rw [step3] at hok; cases hok
      have := level4; omega
    · rw [step4] at hok; cases hok
      have := level5; omega
    · rw [step5] at hok; cases hok
  flowStep := by
    intro sc out hok _ hout h
    rcases h with rfl | rfl
    · rw [step1] at hok; cases hok; exact .inr rfl
    · rw [step2] at hok; cases hok; have := level3; omega
  flowClose := by
    intro sc out hok _ hout _ _ h
    rcases h with rfl | rfl
    · rw [step1] at hok; cases hok; have := level2; omega
    · rw [step2] at hok; cases hok; exact .inr (.inl rfl)
  finish := by
    intro sc hnone _ _ _ _ h
    rcases h.2 with rfl | rfl | rfl | rfl
    · rw [step0] at hnone; cases hnone
    · rw [step3] at hnone; cases hnone
    · rw [step4] at hnone; cases hnone
    · refine ⟨6, ?_⟩
      have hev : tokenEvents ((unwindIndents (st 5) (-1)).emit .streamEnd).tokens = [] := by native_decide
      rw [hev]
      exact grammar

/-- The capstone fold now runs without an assumed ScanTraceGap on `[a]: b`. -/
lemma traceThroughFold : TraceOf input (tokenEvents output) :=
  scan_trace_of_gap input output gap scanTrace.1

#print axioms gap
#print axioms traceThroughFold
end FlowBlockResearch.EndToEndWitness
