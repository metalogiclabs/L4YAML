import L4YAML.Proofs.Coupling.ScannerCoupling
import L4YAML.Proofs.Output.IndexedEmitterScannability.Basic
import L4YAML.Proofs.Coupling.CouplingBridge
import L4YAML.Scanner.IndexedScanner
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.CouplingBridge
open L4YAML.Indexed L4YAML.Proofs.Indexed.EmitterScannability.Basic L4YAML.CharPredicates
namespace TextAudit

/-- Both collectors return exactly the same text for the entire maximal
    [27] run, and stop before the same delimiter. Fuel counts steps, so the
    two callers need only supply enough fuel, not equal fuel. -/
theorem bodyAgreement {input : String} (mid rest : List Char)
    (s : ScannerState) (i : IxCursor input) (acc : String) (f g : Nat)
    (hs : ScannerSurfCorr s ⟨mid ++ rest, s.col⟩)
    (hi : CursorSurfCorrIx i ⟨mid ++ rest, i.pos.col⟩)
    (body : ∀ c ∈ mid, isNbCharBool c = true)
    (stop : rest.head?.any isNbCharBool = false)
    (hf : mid.length ≤ f) (hg : mid.length ≤ g) :
    collectCommentTextLoop s acc f = (acc ++ String.ofList mid, s.advanceN mid.length) ∧
    Scanner.Indexed.collectCommentTextLoop i acc g =
      (acc ++ String.ofList mid, i.advanceN mid.length) ∧
    Scanner.Indexed.skipCommentTextLoop i g = i.advanceN mid.length := by
  induction mid generalizing s i acc f g with
  | nil =>
    have ps : s.peek? = rest.head? := peek_eq_head_of_corr hs
    have pi : i.peek? = rest.head? := by
      cases rest with
      | cons c rest => exact (peek_of_chars_consIx i c rest _ hi).1
      | nil =>
        have e : ¬ i.pos.offset < input.utf8ByteSize := by
          cases hi.chars_from with | at_end _ h => omega
        simp [IxCursor.peek?, e]
    cases f <;> cases g <;> cases rest <;>
      simp [collectCommentTextLoop, Scanner.Indexed.collectCommentTextLoop,
        Scanner.Indexed.skipCommentTextLoop, Scanner.Indexed.peekIsLineBreak,
        ps, pi, ScannerState.advanceN] at stop ⊢ <;>
      (try simp [stop]) <;> rfl
  | cons c mid ih =>
    have ok := body c (by simp)
    have nb : isLineBreakBool c = false := by
      simp [isNbCharBool] at ok
      exact ok.1.1
    have nl := not_isLineBreak_not_newline c (by simp [nb])
    have cr := not_isLineBreak_not_cr c (by simp [nb])
    have ps : s.peek? = some c := peek_eq_head_of_corr hs
    obtain ⟨pi, more⟩ := peek_of_chars_consIx i c (mid ++ rest) _ hi
    have a := advance_non_newline_corr s c (mid ++ rest) hs (L4YAML.Proofs.ScannerCoupling.peek_some_hasMore s c ps) nl cr
    have b := advance_non_newline_corrIx i c (mid ++ rest) hi more nl cr
    have e : s.col + 1 = s.advance.col := a.col_eq
    have d : i.pos.col + 1 = i.advance.pos.col := b.col_eq
    rw [e] at a
    rw [d] at b
    cases f with
    | zero => simp at hf
    | succ f =>
      cases g with
      | zero => simp at hg
      | succ g =>
        have next := ih s.advance i.advance (acc.push c) f g a b
          (fun x hx => body x (by simp [hx])) (by simpa using hf) (by simpa using hg)
        have eq : acc ++ String.ofList (c :: mid) = acc.push c ++ String.ofList mid := by
          apply String.toList_inj.mp
          simp
        rw [eq, show s.advanceN (c :: mid).length = s.advance.advanceN mid.length from rfl,
          show i.advanceN (c :: mid).length = i.advance.advanceN mid.length from rfl]
        simpa only [collectCommentTextLoop, Scanner.Indexed.collectCommentTextLoop,
          Scanner.Indexed.skipCommentTextLoop, Scanner.Indexed.peekIsLineBreak,
          ps, pi, ok, nb, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] using next
#print axioms bodyAgreement
end TextAudit
