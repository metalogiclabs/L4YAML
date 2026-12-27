import L4YAML.Scanner.IndexedScanner
import L4YAML.Surface.Basic
open L4YAML L4YAML.CharPredicates L4YAML.Indexed L4YAML.Scanner.Indexed L4YAML.Surface

theorem quotedControl {input : String} (c : IxCursor input) (ch : Char)
    (h : c.peek? = some ch) (bad : isNbJsonBool ch = false)
    (br : isLineBreakBool ch = false) (ws : isWhiteSpaceBool ch = false)
    (dq : isDoubleQuoteBool ch = false) (sq : isSingleQuoteBool ch = false)
    (esc : isEscapeBool ch = false) (acc pending : String) (n : Nat) :
    collectDoubleQuotedLoopIx c acc pending (n+1) = none ∧
    collectSingleQuotedLoopIx c acc pending (n+1) = none := by
  simp [collectDoubleQuotedLoopIx, collectSingleQuotedLoopIx, h, bad, br, ws, dq, sq, esc]

theorem shorthandConsumes {xs ys : List Char} (h : ShorthandSuffix xs ys) :
    ys.length < xs.length := by
  obtain ⟨run, rfl, ok⟩ := h
  cases run with
  | nil => contradiction
  | cons => simp; omega

theorem rejectMissingSuffix (handle : String) (h : 1 < handle.length) :
    tagPayloadOk handle [] = false := by simp [tagPayloadOk, h]

#print axioms quotedControl
#print axioms shorthandConsumes
#print axioms rejectMissingSuffix

/-- Every non-layout C0 character meets all the branch conditions above. -/
theorem c0Conditions : ∀ n : Fin 32, n.val ≠ 9 → n.val ≠ 10 → n.val ≠ 13 →
    let ch := Char.ofNat n.val
    isNbJsonBool ch = false ∧ isLineBreakBool ch = false ∧
    isWhiteSpaceBool ch = false ∧ isDoubleQuoteBool ch = false ∧
    isSingleQuoteBool ch = false ∧ isEscapeBool ch = false := by
  decide

theorem rejectC0 {input : String} (c : IxCursor input) (n : Fin 32)
    (h : c.peek? = some (Char.ofNat n.val))
    (t : n.val ≠ 9) (l : n.val ≠ 10) (r : n.val ≠ 13)
    (acc pending : String) (fuel : Nat) :
    collectDoubleQuotedLoopIx c acc pending (fuel+1) = none ∧
    collectSingleQuotedLoopIx c acc pending (fuel+1) = none := by
  obtain ⟨a,b,d,e,f,g⟩ := c0Conditions n t l r
  exact quotedControl c _ h a b d e f g acc pending fuel

#print axioms rejectC0
