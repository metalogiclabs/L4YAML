import L4YAML.Scanner.IndexedDispatch
import L4YAML.Scanner.SimpleKey
import L4YAML.Surface.Node

open L4YAML L4YAML.Scanner L4YAML.Scanner.Indexed L4YAML.Surface
namespace ImplicitKeyAudit

set_option maxHeartbeats 1000000

def invalid (possible flow seq explicitKey : Bool) (line startLine col startCol : Nat) : Prop :=
  possible = true ∧ (flow = false ∨ (seq = true ∧ explicitKey = false)) ∧
    (startLine ≠ line ∨ startCol + 1024 < col)

private theorem guard {p f q : Bool} {e : Option Nat} {l a c b : Nat}
    (h : invalid p f q e.isSome l a c b) :
    (p && (!f || (q && e.isNone)) && (a != l || c > b + 1024)) = true := by
  simp [invalid, and_assoc] at *
  exact h

theorem legacyGuard (s : ScannerState)
    (h : invalid s.simpleKey.possible s.inFlow s.isInFlowSequence s.explicitKeyLine.isSome
      s.line s.simpleKey.pos.line s.col s.simpleKey.pos.col) :
    scanValueValidate s = .error (.invalidImplicitKey s.line) := by
  unfold scanValueValidate
  simp only [guard h, ↓reduceIte]
  rfl

theorem indexedGuard {input : String} (s : ScannerStateIx input)
    (h : invalid s.simpleKey.possible s.inFlow s.isInFlowSequence s.explicitKeyLine.isSome
      s.cursor.pos.line s.simpleKey.cursor.pos.line s.cursor.pos.col s.simpleKey.cursor.pos.col) :
    s.scanValueValidateIx = .error (.invalidImplicitKey s.cursor.pos.line) := by
  unfold ScannerStateIx.scanValueValidateIx
  simp only [guard h, ↓reduceIte]
  rfl

theorem aligned {p f q e : Bool} {l a c b : Nat} {s t : SurfPos}
    (hp : p = true) (hc : f = false ∨ (q = true ∧ e = false))
    (hl : a = l) (width : c - b = s.chars.length - t.chars.length) :
    invalid p f q e l a c b ↔ ¬ ImplicitKeySpan s t := by
  simp only [invalid, hp, hc, hl, ImplicitKeySpan, true_and, ne_eq, not_true_eq_false, false_or]
  omega

theorem valueBound {s t : ScannerState} (ok : scanValue s = .ok t)
    (live : s.simpleKey.possible = true) (implicit : s.explicitKeyLine = none)
    (context : s.inFlow = false ∨ s.isInFlowSequence = true) :
    s.simpleKey.pos.line = s.line ∧ s.col ≤ s.simpleKey.pos.col + 1024 := by
  apply Classical.byContradiction
  intro bad
  have h := legacyGuard s ⟨live, context.imp_right (fun q => ⟨q, by simp [implicit]⟩),
    by omega⟩
  have clear : scanValueClearKey s = s := by simp [scanValueClearKey, implicit]
  unfold scanValue at ok
  simp only [clear, h, bind, Except.bind] at ok
  contradiction

theorem valueBoundIx {input : String} {s t : ScannerStateIx input} (ok : s.scanValueIx = .ok t)
    (live : s.simpleKey.possible = true) (implicit : s.explicitKeyLine = none)
    (context : s.inFlow = false ∨ s.isInFlowSequence = true) :
    s.simpleKey.cursor.pos.line = s.cursor.pos.line ∧
    s.cursor.pos.col ≤ s.simpleKey.cursor.pos.col + 1024 := by
  apply Classical.byContradiction
  intro bad
  have h := indexedGuard s ⟨live, context.imp_right (fun q => ⟨q, by simp [implicit]⟩),
    by omega⟩
  have clear : s.scanValueClearKeyIx = s := by simp [ScannerStateIx.scanValueClearKeyIx, implicit]
  unfold ScannerStateIx.scanValueIx at ok
  simp only [clear, h, bind, Except.bind] at ok
  contradiction

#print axioms legacyGuard
#print axioms indexedGuard
#print axioms aligned
#print axioms valueBound
#print axioms valueBoundIx
end ImplicitKeyAudit
