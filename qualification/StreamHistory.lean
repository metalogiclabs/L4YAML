import StreamStamp
import StreamCensus
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.StreamGuardWalk L4YAML.Tests.Guards.StreamGuardSource
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.ScanKeyUp
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
namespace L4YAML.Tests.Guards.StreamSites

open L4YAML.Tests.Guards.Section77Residual
open L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarStreamClosure

def LineHistory : Prop :=
  ∀ i s p c, Member i → ScanPrefix i s → Reach s p c →
    let a := adOf p
    a.inFlow=false →
    ((((c='-' ∧ isBlockEntryCandidate a=true) ∨
       (c='?' ∧ isKeyCandidate a=true ∧ flowKeyPredecessorOk a=true ∧ flowKeyFollowerOk a=true)) →
       ¬Clash a) ∧
     (c=':' → isValueCandidate a=true → a.implicitValueLine≠some a.line))

lemma mandatory (h : Section77) : LineHistory := by
  intro i s p c hm path hr a hz
  have no (k : Nat) (hd : Due a c k) : False := by
    obtain ⟨e,he⟩ := conflict hz hd
    have hx := site_implies_refusal ⟨s,path,.inl (indicator_step ⟨p,c,hr,he⟩)⟩
    have complete := (section77_iff_scanner UniversalShape27.shape27 UniversalParserPaid.shapeAt_28
      CompleteParserCensus.shapeAt_30 CompleteParserCensus.shapeAt_36
      UniversalParserPaid.shapeAt_41 KeyContentComplete.traceAll_universal).mp h
    obtain ⟨t,ht⟩ := complete i hm.1 hm.2
    rw [ht] at hx; cases hx
  exact ⟨fun hg hh => no 25 (.inl ⟨rfl,hg,hz,hh⟩),fun hc hv =>
    fun hl => no 26 (.inr ⟨hc,hv,.inl ⟨rfl,hz,hl⟩⟩)⟩

lemma supports (h : LineHistory) (k : Nat) (hk : k=25 ∨ k=26) : ScansAt k := by
  intro i e herr he hm
  obtain ⟨s,path,hx⟩ := refusal_local herr
  rcases hx with hx|⟨hn,hx⟩
  · have hi : IndicatorError e := by unfold IndicatorError; omega
    obtain ⟨p,c,hr,hb⟩ := (step_split hm path hx).2.2 hi
    have hz := block_depth hm path hx hr hb
    have hh := h i s p c hm path hr hz
    rcases site hi hb hz with ⟨_,hg,_,hc⟩|⟨hc,hv,⟨_,_,hl⟩|⟨h42,hs⟩⟩
    · exact hh.1 hg hc
    · exact hh.2 hc hv hl
    · omega
  · have := end_support hm path (stream_eof hm path hn) hn hx
    omega

theorem exact_history : Section77 ↔ LineHistory ∧ ∀ k, k ∈ [0,19,30,36,41] → ScansAt k := by
  have he : StreamCensus.residual=[0,19,25,26,30,36,41] := by decide
  constructor
  · intro h
    refine ⟨mandatory h,fun k hk => StreamCensus.section77.mp h k ?_⟩
    rw [he]; simp at hk ⊢; omega
  · rintro ⟨h,ht⟩
    apply StreamCensus.section77.mpr
    intro k hk
    rw [he] at hk
    by_cases hx : k=25 ∨ k=26
    · exact supports h k hx
    · apply ht; simp at hk ⊢; omega

#print axioms exact_history
end L4YAML.Tests.Guards.StreamSites
