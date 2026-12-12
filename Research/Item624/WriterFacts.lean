import Lean
import L4YAML.Proofs.Production.StreamAccum

set_option autoImplicit false
namespace L4YAML.Proofs.Item624
open L4YAML.Scanner PreprocessIndentStable StreamAccum

/-- Carry strictness over the actual preprocess, directive reset and indicator dispatch. -/
theorem writer_mono {s prep t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s = .ok (some (prep, c)))
    (hd : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then
        { prep with allowDirectives := false, documentEverStarted := true }
       else prep) c = .ok (some t))
    (hm : IndentStackMono.Mono s) (hb : IndentStackBase.SentinelBase s) :
    IndentStackMono.Mono t := by
  have hmp := IndentStackMono.preprocess_mono hp hm
  have hbp := IndentStackBase.preprocess_base hp hb
  split at hd <;> exact IndentStackMono.dispatchBlockIndicators_mono hd hmp hbp

/-- Read item 621's stack and token properties back from the six writers.
    The guard is supplied by the writer proof, not derived from this lemma. -/
theorem writer_facts {s prep t : ScannerState} {c : Char} {n : Nat}
    (hp : scanNextToken_preprocess s = .ok (some (prep, c)))
    (hd : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then
        { prep with allowDirectives := false, documentEverStarted := true }
       else prep) c = .ok (some t))
    (hm : IndentStackMono.Mono s) (hb : IndentStackBase.SentinelBase s)
    (floor : IndentFloor t (n + 1)) (top : t.currentIndent ≤ (n : Int))
    (guardClosed : ValueTail.openAt t n = false) :
    t.currentIndent = (n : Int) ∧ IndentStackMono.Mono t ∧
      (∃ e, t.indents.back? = some e ∧ e.column = (n : Int) ∧ e.isSequence = false) ∧
      sameIndentSequenceOpen t.tokens n = false := by
  have lo := floor.2
  unfold minContentIndentOf at lo
  have heq : t.currentIndent = (n : Int) := by omega
  obtain ⟨walk, stack⟩ := Bool.or_eq_false_iff.mp guardClosed
  refine ⟨heq, writer_mono hp hd hm hb, ?_, walk⟩
  unfold ScannerState.currentIndent at heq
  cases h : t.indents.back? with
  | none => rw [h] at heq; simp at heq
  | some e =>
    rw [h] at heq
    change e.column = (n : Int) at heq
    refine ⟨e, rfl, heq, Bool.eq_false_iff.mpr ?_⟩
    intro hseq
    have mem : e ∈ t.indents := by
      rw [Array.back?_eq_getElem?] at h
      exact Array.mem_of_getElem? h
    have hit : t.indents.any (fun l => l.isSequence && l.column == (n : Int)) = true := by
      obtain ⟨i, hi, eq⟩ := Array.mem_iff_getElem.mp mem
      exact Array.any_eq_true.mpr ⟨i, hi, by simp [eq, hseq, heq]⟩
    exact Bool.false_ne_true (stack.symm.trans hit)

#print axioms writer_mono
#print axioms writer_facts
end L4YAML.Proofs.Item624
