import L4YAML.Proofs.Production.Acceptance.Quoted
import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf

namespace L4YAML.Tests.Guards.FlowCommentSeparatorTransport

/-- Original flow grammar's terminal punctuation, plus the first comment
character. Colon has the original delimiter follower, not a plain colon. -/
inductive Boundary : SurfPos → Prop where
  | comment (r : List Char) (col : Nat) : Boundary ⟨'#'::r,col⟩
  | comma (r : List Char) (col : Nat) : Boundary ⟨','::r,col⟩
  | seqEnd (r : List Char) (col : Nat) : Boundary ⟨']'::r,col⟩
  | mapEnd (r : List Char) (col : Nat) : Boundary ⟨'}'::r,col⟩
  | colon (r : List Char) (col : Nat) (h : ColonFollow r) : Boundary ⟨':'::r,col⟩

/-- The lexical prefix of a source separator up to its first boundary.
Unlike scalar continuation lines, these trivia lines do not carry the
enclosing collection's indentation constraint. -/
inductive Trivia : SurfPos → Prop where
  | boundary {q r : SurfPos} : GStar SSWhite q r → Boundary r → Trivia q
  | blank {q r t : SurfPos} : GStar SSWhite q r → SBBreakOk r t → Trivia t → Trivia q

lemma boundary_of_litStop {p : SurfPos} (h : LitStop p) : Boundary p := by
  obtain ⟨cs,col⟩ := p
  cases cs with
  | nil => simp [LitStop] at h
  | cons c r =>
    simp only [LitStop] at h
    rcases h with rfl | rfl | rfl | ⟨rfl,hc⟩
    · exact .comma r col
    · exact .seqEnd r col
    · exact .mapEnd r col
    · exact .colon r col hc

/-- A real separator-line certificate is sufficient for the native, ungated
probe; no guessed scanner success and no indentation oracle. -/
lemma probe_accepts {q : SurfPos} (h : Trivia q) :
    ∀ (s : ScannerState) (fuel : Nat), ScannerSurfCorr s q →
      q.chars.length < fuel → flowPlainSeparatorAhead s fuel = true := by
  induction h with
  | boundary hw hb =>
    intro sc fuel hc hf
    cases fuel with
    | zero => omega
    | succ f =>
      cases hb with
      | comment r col =>
        have hc' := (skipWhitespace_accepts sc hw hc (by simp) (by simp)).1
        simp [flowPlainSeparatorAhead,(peek_of_corr hc').1,isLineBreakBool,isLineFeedBool,isCarriageReturnBool]
      | comma r col =>
        have hc' := (skipWhitespace_accepts sc hw hc (by simp) (by simp)).1
        simp [flowPlainSeparatorAhead,(peek_of_corr hc').1,isLineBreakBool,isLineFeedBool,isCarriageReturnBool]
      | seqEnd r col =>
        have hc' := (skipWhitespace_accepts sc hw hc (by simp) (by simp)).1
        simp [flowPlainSeparatorAhead,(peek_of_corr hc').1,isLineBreakBool,isLineFeedBool,isCarriageReturnBool]
      | mapEnd r col =>
        have hc' := (skipWhitespace_accepts sc hw hc (by simp) (by simp)).1
        simp [flowPlainSeparatorAhead,(peek_of_corr hc').1,isLineBreakBool,isLineFeedBool,isCarriageReturnBool]
      | colon r col hfol =>
        have hc' := (skipWhitespace_accepts sc hw hc (by simp) (by simp)).1
        have hp := (peek_of_corr hc').1
        have hnext : (skipWhitespace sc).peekAt? 1 = r.head? := by rw [peekAt_of_corr hc' 1]; cases r <;> rfl
        simp [flowPlainSeparatorAhead,hp,isLineBreakBool,isLineFeedBool,isCarriageReturnBool,collectPlainScalar_terminates?,hnext]
        cases r with
        | nil => rfl
        | cons c cs =>
          simp only [ColonFollow] at hfol
          rcases hfol with rfl | rfl | rfl | rfl | hfi
          · rfl
          · rfl
          · rfl
          · rfl
          · simp [(isFlowIndicator_iff _).mpr hfi]
  | @blank q r t hw hb _ ih =>
    intro sc fuel hc hf
    obtain ⟨c,rest,he,hlb⟩ := SBBreakOk.head hb
    have hnsp : r.chars.head? ≠ some ' ' := by
      rw [he]; simp [lineBreak_ne_space hlb]
    have hnt : r.chars.head? ≠ some '\t' := by
      rw [he]; simp [lineBreak_ne_tab hlb]
    obtain ⟨hc₁,_⟩ := skipWhitespace_accepts sc hw hc hnsp hnt
    have hp := (peek_eq_head_of_corr hc₁).trans (show r.chars.head? = some c by rw [he]; rfl)
    obtain ⟨hc₂,_⟩ := consumeNewline_accepts (skipWhitespace sc) hb hc₁
    have hlen := GStar_SSWhite_length hw
    have hlt := SBBreakOk.length_lt hb
    cases fuel with
    | zero => omega
    | succ f =>
      simp [flowPlainSeparatorAhead,hp,hlb,ih _ f hc₂ (by omega)]

/-- The repaired loop really stops at the pre-fold cursor on the whole
certified separator family, even if the old speculative scalar fold refuses.
Actual separator validation remains with the next scanner preprocessing. -/
lemma failed_fold_rewinds {q r : SurfPos} {s : ScannerState} {c : Char}
    {content spaces : String} {fuel ci : Nat} {e : ScanError}
    (hc : ScannerSurfCorr s q) (hb : SBBreakOk q r) (ht : Trivia r)
    (hp : s.peek?=some c) (hterm : collectPlainScalar_terminates? c s content spaces true=none)
    (hfold : foldQuotedNewlines s=.error e) :
    collectPlainScalarLoop s content spaces (fuel+1) true ci s.inputEnd =
      .ok {content,spaces,state:=s,terminated:=true} := by
  obtain ⟨d,ds,he,hlb⟩ := SBBreakOk.head hb
  have hdk : s.peek?=some d := (peek_eq_head_of_corr hc).trans (by rw [he]; rfl)
  have heq := Option.some.inj (hp.symm.trans hdk)
  subst d
  have hc' := (consumeNewline_accepts s hb hc).1
  have hlen := fuel_of_corr hc
  have hlt := SBBreakOk.length_lt hb
  have hprobe := probe_accepts ht (consumeNewline s) (s.inputEnd-s.offset+1) hc' (by omega)
  simp [collectPlainScalarLoop,hp,hterm,hlb,hfold,hprobe]

#print axioms probe_accepts
#print axioms failed_fold_rewinds
end L4YAML.Tests.Guards.FlowCommentSeparatorTransport
