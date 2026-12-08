import L4YAML.Proofs.Production.StreamAccum

/-! Item 583: exact boundary of a usable cover.  These statements deliberately
do not claim that arbitrary parks produce total coverage. -/
set_option autoImplicit false
namespace L4YAML.Proofs.StreamAccum.Item583ZeroFloor
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- A partial cover becomes total exactly when the still-open lower mapping
levels are named by the SAME continuation. -/
theorem fullCover_iff_lower {s : ScannerState} {ks : List FrameLevel}
    {lo : Nat} (h : IndentStackCover.Covered lo ks s) :
    IndentStackCover.Covered 0 ks s ↔
      ∀ e ∈ s.indents, e.isSequence = false →
        (0 : Int) ≤ e.column → e.column < (lo : Int) →
        FrameLevel.map e.column.toNat ∈ ks := by
  constructor
  · intro hc e hm hk hn _
    exact hc e hm hk (by simpa using hn)
  · intro hc e hm hk hn
    by_cases hf : (lo : Int) ≤ e.column
    · exact h e hm hk hf
    · exact hc e hm hk (by simpa using hn) (by omega)

/-- The precise evidence-erasure negative control: if even one live lower
mapping frame has been omitted, the zero-floor contract is impossible. -/
theorem missingMapping_blocksFullCover {s : ScannerState}
    {ks : List FrameLevel} {e : IndentEntry}
    (hm : e ∈ s.indents) (hk : e.isSequence = false)
    (hn : (0 : Int) ≤ e.column)
    (missing : FrameLevel.map e.column.toNat ∉ ks) :
    ¬ IndentStackCover.Covered 0 ks s :=
  fun hc => missing (hc e hm hk (by simpa using hn))

/-- The producer's zero-floor cover pays the popped-landing floor for EVERY
column without adding a consumer-side bound. It still distinguishes sequences. -/
theorem poppedLanding_ofFullCover {sc s_prep : ScannerState} {c : Char}
    {ks : List FrameLevel}
    (hok : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hpop : s_prep.indents ≠ sc.indents)
    (hbase : IndentStackBase.SentinelBase sc)
    (hc : IndentStackCover.Covered 0 ks sc) :
    FrameLevel.map s_prep.col ∈ ks ∨
      ∃ e, s_prep.indents.back? = some e ∧ e.isSequence = true ∧
        e.column = (s_prep.col : Int) :=
  preprocess_landing_mem_or_seq hok hpop hbase (Nat.zero_le _) hc

/-- The original floor permits a lower landing outside its scope. This is an
arithmetic control, not a reachable-state or universal grammar refutation. -/
example : IndentStackCover.Floor 2 4 [FrameLevel.map 2] ∧ ¬ 2 ≤ 0 := by
  constructor
  · constructor
    · decide
    · intro e he
      have he' : e = FrameLevel.map 2 := by simpa using he
      subst e
      decide
  · decide

#print axioms fullCover_iff_lower
#print axioms missingMapping_blocksFullCover
#print axioms poppedLanding_ofFullCover
end L4YAML.Proofs.StreamAccum.Item583ZeroFloor
