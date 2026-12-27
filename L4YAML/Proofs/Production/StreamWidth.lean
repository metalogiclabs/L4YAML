module

public import L4YAML.Scanner.SimpleKey
public import L4YAML.Surface.Node
public import L4YAML.Proofs.Coupling.CouplingBridge
@[expose] public section Blanket
open L4YAML.CharPredicates
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.CouplingBridge
namespace StreamWidth

/-- Source progress cannot exceed column progress on the saved line.
    A single cursor history suffices, even when the first column discounts a BOM. -/
def Tracks (k : SimpleKeyState) (a : SurfPos) (s : ScannerState) (p : SurfPos) : Prop :=
  k.pos.line = s.line → a.chars.length + k.pos.col ≤ p.chars.length + s.col

theorem save {s : ScannerState} {k : SimpleKeyState} {a : SurfPos}
    (col : k.pos.col = s.col) : Tracks k a s a := by
  intro _
  simp [col]

theorem step {s t : ScannerState} {k : SimpleKeyState} {a p q : SurfPos}
    (tr : Tracks k a s p) (floor : k.pos.line ≤ s.line)
    (mono : s.line ≤ t.line)
    (progress : s.line = t.line → p.chars.length + s.col ≤ q.chars.length + t.col) :
    Tracks k a t q := by
  intro same
  exact Nat.le_trans (tr (by omega)) (progress (by omega))

theorem validated {s : ScannerState}
    (ok : scanValueValidate s = .ok ())
    (live : s.simpleKey.possible = true)
    (ctx : s.inFlow = false ∨ s.isInFlowSequence = true ∧ s.explicitKeyLine = none) :
    s.simpleKey.pos.line = s.line ∧ s.col ≤ s.simpleKey.pos.col + 1024 := by
  apply Classical.byContradiction
  intro bad
  have hit : (s.simpleKey.possible && (!s.inFlow || (s.isInFlowSequence && s.explicitKeyLine.isNone))
      && (s.simpleKey.pos.line != s.line || s.col > s.simpleKey.pos.col + 1024)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
      bne_iff_ne, decide_eq_true_eq]
    exact ⟨⟨live, ctx⟩, by omega⟩
  unfold scanValueValidate at ok
  simp only [hit, ↓reduceIte] at ok
  contradiction

theorem atColon {s t : ScannerState} {a p : SurfPos}
    (ok : scanValue s = .ok t)
    (live : (scanValueClearKey s).simpleKey.possible = true)
    (ctx : (scanValueClearKey s).inFlow = false ∨
      (scanValueClearKey s).isInFlowSequence = true ∧ (scanValueClearKey s).explicitKeyLine = none)
    (tr : Tracks (scanValueClearKey s).simpleKey a (scanValueClearKey s) p) :
    ImplicitKeySpan a p := by
  unfold scanValue at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  · rename_i u h
    cases u
    obtain ⟨line, col⟩ := validated h live ctx
    have := tr line
    unfold ImplicitKeySpan
    omega

/-- Exact boundary under the older, weaker independent endpoint inequalities.
    A one-column discrepancy can hide only a 1025-character key. -/
theorem exceptionalWidth (n saved cur : Nat)
    (weak : n + saved ≤ cur + 1) (accept : cur ≤ saved + 1024)
    (wrong : ¬ n ≤ 1024) :
    n = 1025 ∧ cur = saved + 1024 ∧ n + saved = cur + 1 := by omega

theorem white {a b : SurfPos} (w : GStar SSWhite a b) :
    a.chars.length + a.col = b.chars.length + b.col := by
  induction w with
  | nil => rfl
  | cons _ _ _ h _ ih =>
    rw [← ih]
    cases h <;> simp <;> omega

/-- The block handoff consumes the parked width, not a hypothesis about
    the final key. Separation may include arbitrarily many spaces and tabs. -/
theorem blockAtColon {s t : ScannerState} {a b p : SurfPos} {k : Nat}
    (ok : scanValue s = .ok t) (block : s.inFlow = false)
    (live : s.simpleKey.possible = true) (same : s.simpleKey.pos.line = s.line)
    (behind : s.simpleKey.pos.offset ≠ s.offset) (saved : s.simpleKey.pos.col = k)
    (corr : ScannerSurfCorr s p) (ws : GStar SSWhite b p)
    (park : a.chars.length + k ≤ b.chars.length + b.col) :
    ImplicitKeySpan a p := by
  have clear : scanValueClearKey s = s := by
    unfold scanValueClearKey
    split
    · rename_i ek h
      by_cases e : s.simpleKey.pos.line = ek
      · simp [same, ← e]
      · simp [behind, e]
    · rfl
  apply atColon ok
  · rw [clear]; exact live
  · rw [clear]; exact .inl block
  · rw [clear]
    intro _
    rw [saved, ← corr.col_eq, ← white ws]
    exact park
end StreamWidth

end Blanket
