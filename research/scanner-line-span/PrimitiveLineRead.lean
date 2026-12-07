module
public import LineRead
public import L4YAML.Proofs.Production.ScalarProduction
public import L4YAML.Proofs.Scanner.ScannerLinePreservation
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.ScalarProduction L4YAML.Proofs.SurfaceSpan

/-- A real character advance produces the span/line relation at its
    actual output cursor. Every premise is a current scanner projection
    or the existing scanner/surface correspondence. -/
lemma advance_read {sc : ScannerState} {sp : SurfPos} {c : Char}
    (corr : ScannerSurfCorr sc sp) (peek : sc.peek? = some c) :
    ∃ ending, ScannerSurfCorr sc.advance ending ∧ LineRead sp ending sc.line sc.advance.line := by
  obtain ⟨rest,shape⟩ := peek_some_sp corr peek
  subst shape
  have more := peek_some_hasMore sc c peek
  by_cases lf : c = '\n'
  · subst c
    have ending := advance_newline_corr sc rest corr more
    have line := advance_line_succ_of_break sc '\n' peek (by decide)
    exact ⟨_,ending,LineRead.of_strict ⟨['\n'],rfl⟩ (by omega)⟩
  · by_cases cr : c = '\r'
    · subst c
      have ending := advance_cr_corr sc rest corr more
      have line := advance_line_succ_of_break sc '\r' peek (by decide)
      exact ⟨_,ending,LineRead.of_strict ⟨['\r'],rfl⟩ (by omega)⟩
    · have ending := advance_non_newline_corr sc c rest corr more lf cr
      have line := advance_preserves_line_of_ne_break sc c peek lf cr
      have safe : ¬ isLineBreakProp c := by
        simp [isLineBreakProp,isLineFeedProp,isCarriageReturnProp,lf,cr]
      exact ⟨_,ending,LineRead.of_unbroken ⟨[c],rfl⟩ line.symm (no_break_single safe)⟩

/-- The complete newline operation increments once, including CRLF.
    Kernel decisions replace the existing helper's two native constant
    decisions, so this new boundary uses standard foundations only. -/
lemma newline_line_succ {sc : ScannerState} {c : Char}
    (peek : sc.peek? = some c) (breaks : isLineBreakBool c = true) :
    (consumeNewline sc).line = sc.line+1 := by
  unfold consumeNewline
  split
  · rename_i actual
    exact advance_line_succ_of_break sc '\n' actual (by decide)
  · rename_i actual
    have step := advance_line_succ_of_break sc '\r' actual (by decide)
    dsimp only
    split <;> exact step
  · rename_i notLF notCR
    exfalso
    simp only [isLineBreakBool,isLineFeedBool,isCarriageReturnBool,Bool.or_eq_true,beq_iff_eq] at breaks
    rcases breaks with rfl | rfl
    · exact notLF peek
    · exact notCR peek

/-- Whole CRLF is one valid read boundary. The raw internal LF offset
    update is covered by this actual producer, rather than being assumed
    to preserve a false "every break increments the line" invariant. -/
lemma newline_read {sc : ScannerState} {sp : SurfPos} {c : Char}
    (corr : ScannerSurfCorr sc sp) (peek : sc.peek? = some c) (breaks : isLineBreakBool c = true) :
    ∃ ending, ScannerSurfCorr (consumeNewline sc) ending ∧ LineRead sp ending sc.line (consumeNewline sc).line := by
  obtain ⟨ending,syntaxAtEnd,atEnd⟩ := consumeNewline_sbreak_corr sc sp c corr peek breaks
  have suffix := sbBreak_suffix syntaxAtEnd
  have line := newline_line_succ peek breaks
  exact ⟨ending,atEnd,LineRead.of_strict (span_of_suffix suffix) (by omega)⟩
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
