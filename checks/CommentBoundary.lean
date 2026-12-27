import Tests.Guards.Proofs.OwedHereFlow
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge

namespace CommentBoundary
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

-- The previous separator skipped every non-break character after '#'.
private def oldSkip : Bool → List Char → Nat → SurfPos
  | _, [], col => ⟨[], col⟩
  | false, c :: cs, col =>
      if c = ' ' ∨ c = '\t' then oldSkip false cs (col + 1)
      else if c = '\n' ∨ c = '\r' then oldSkip false cs 0
      else if c = '#' then oldSkip true cs (col + 1)
      else ⟨c :: cs, col⟩
  | true, c :: cs, col =>
      if c = '\n' ∨ c = '\r' then oldSkip false cs 0 else oldSkip true cs (col + 1)

example : skipSep ⟨['#','\u0000'],0⟩ = ⟨['\u0000'],1⟩ := by rfl
example : skipSep ⟨['#','\uFEFF'],0⟩ = ⟨['\uFEFF'],1⟩ := by rfl
example : skipSep ⟨['#','x'],0⟩ = ⟨[],2⟩ := by rfl

/-- The previous universal landing statement is false even at the initial state. -/
theorem preprocessingInsufficient :
    ¬ (∀ {s p : ScannerState} {sp : SurfPos} {c : Char}, ScannerSurfCorr s sp →
      scanNextToken_preprocess s = .ok (some (p,c)) →
      ∃ sq, ScannerSurfCorr p sq ∧ oldSkip false sp.chars sp.col = oldSkip false sq.chars sq.col) := by
  intro claim
  let s := ScannerState.mk' "#\u0000"
  have hc : ScannerSurfCorr s ⟨['#','\u0000'],0⟩ :=
    initial_corr _ _ (chars_from_zero_toList "#\u0000")
  have check : (match scanNextToken_preprocess s with
    | .ok (some (_,c)) => c == '\u0000'
    | _ => false) = true := by decide +kernel
  split at check <;> try contradiction
  rename_i p c hp
  have eq : c = '\u0000' := by simpa using check
  subst c
  obtain ⟨q,hq,he⟩ := claim hc hp
  have head := (peek_eq_head_of_corr hq).symm.trans
    (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hp)
  rcases q with ⟨_ | ⟨ch,rest⟩,k⟩
  · contradiction
  simp at head
  subst ch
  simp [oldSkip] at he

#print axioms preprocessingInsufficient
end CommentBoundary

#print axioms L4YAML.Tests.Guards.OwedHere.land_skip
