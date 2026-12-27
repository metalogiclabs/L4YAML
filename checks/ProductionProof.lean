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
