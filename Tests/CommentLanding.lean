import L4YAML.Proofs.Production.PreprocessProduction
import L4YAML.Proofs.Scanner.ScanStrictCoupling
import L4YAML.Proofs.Scanner.PendingKeySound
open L4YAML L4YAML.Scanner L4YAML.CharPredicates L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.ScanStrictCoupling L4YAML.Proofs.ScannerCorrectness
namespace CommentLanding

private lemma afterSkip {s w u : ScannerState} {c d : Char}
    (skip : skipToContent s = .ok w) (pk : w.peek? = some c)
    (ok : scanNextToken_preprocess s = .ok (some (u,d))) : d = c := by
  unfold scanNextToken_preprocess at ok
  simp only [bind, Except.bind, pure, Except.pure, skip] at ok
  split at ok
  · cases ok
  split at ok <;> split at ok <;> try cases ok
  all_goals
    split at ok
    · cases ok
    · rename_i v ev
      have eq := (Prod.mk.inj (Option.some.inj (Except.ok.inj ok))).2
      subst v
      rw [L4YAML.Proofs.PendingKeySound.closeStaleExplicitKey_peek, saveSimpleKey_peek] at ev
      simp only [ScannerState.peek?, unwindIndents_offset_eq, unwindIndents_inputEnd_eq,
        unwindIndents_input_eq] at ev
      exact Option.some.inj (ev.symm.trans pk)

private lemma cannotEnd {s w : ScannerState} {c : Char}
    (skip : skipToContent s = .ok w) (pk : w.peek? = some c)
    (ok : scanNextToken_preprocess s = .ok none) : False := by
  unfold scanNextToken_preprocess at ok
  simp only [bind, Except.bind, pure, Except.pure, skip] at ok
  split at ok
  · rename_i h
    have lt := L4YAML.Proofs.ScannerCoupling.peek_some_hasMore w c pk
    simp [ScannerState.hasMore, lt] at h
  split at ok <;> split at ok <;> try cases ok
  all_goals
    split at ok
    · rename_i ev
      rw [L4YAML.Proofs.PendingKeySound.closeStaleExplicitKey_peek, saveSimpleKey_peek] at ev
      simp only [ScannerState.peek?, unwindIndents_offset_eq, unwindIndents_inputEnd_eq,
        unwindIndents_input_eq] at ev
      cases ev.symm.trans pk
    · cases ok

set_option maxHeartbeats 1200000 in
theorem acceptedLanding {s w : ScannerState} {t : Option ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr s sp) (skip : skipToContent s = .ok w)
    (next : scanNextToken s = .ok t) :
    ∀ c, w.peek? = some c → isNbCharBool c = true := by
  intro c pk
  by_cases yes : isNbCharBool c = true
  · exact yes
  unfold scanNextToken at next
  simp only [bind, Except.bind, pure, Except.pure] at next
  split at next
  · cases next
  rename_i x hx
  cases x with
  | none => exact (cannotEnd skip pk hx).elim
  | some pair =>
    obtain ⟨u,d⟩ := pair
    have eq := afterSkip skip pk hx
    subst d
    obtain ⟨a,ha⟩ := scanNextToken_preprocess_corr _ _ corr _ _ hx
    obtain ⟨r,hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars u a c ha (preprocess_peek_eq _ _ _ hx)
    have z := peekAt_zero_corr u a ha c r hr
    have n0 : c ≠ '-' := by intro h; subst c; exact yes (by decide)
    have n1 : c ≠ '.' := by intro h; subst c; exact yes (by decide)
    have n2 : c ≠ '%' := by intro h; subst c; exact yes (by decide)
    have n3 : c ≠ '[' := by intro h; subst c; exact yes (by decide)
    have n4 : c ≠ ']' := by intro h; subst c; exact yes (by decide)
    have n5 : c ≠ '{' := by intro h; subst c; exact yes (by decide)
    have n6 : c ≠ '}' := by intro h; subst c; exact yes (by decide)
    have n7 : c ≠ ',' := by intro h; subst c; exact yes (by decide)
    have n8 : c ≠ '?' := by intro h; subst c; exact yes (by decide)
    have n9 : c ≠ ':' := by intro h; subst c; exact yes (by decide)
    have n10 : c ≠ '&' := by intro h; subst c; exact yes (by decide)
    have n11 : c ≠ '*' := by intro h; subst c; exact yes (by decide)
    have n12 : c ≠ '!' := by intro h; subst c; exact yes (by decide)
    have n13 : c ≠ '|' := by intro h; subst c; exact yes (by decide)
    have n14 : c ≠ '>' := by intro h; subst c; exact yes (by decide)
    have n15 : c ≠ '"' := by intro h; subst c; exact yes (by decide)
    have n16 : c ≠ '\'' := by intro h; subst c; exact yes (by decide)
    have plain (p : ScannerState) : canStartPlainScalarBool c (p.peekAt? 1) p.inFlow = false := by
      simp [canStartPlainScalarBool,n0,n8,n9]
      simp [isNbCharBool] at yes
      grind
    have st : atDocumentStart u = false := by simp [atDocumentStart,z,n0]
    have en : atDocumentEnd u = false := by simp [atDocumentEnd,z,n1]
    simp [scanNextToken_dispatchStructural, scanNextToken_dispatchFlowIndicators,
      scanNextToken_dispatchBlockIndicators, scanNextToken_dispatchContent, st, en,
      plain, pure, Except.pure, bind, Except.bind, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16] at next
    repeat' split at next
    all_goals try cases next
    all_goals rename_i impossible
    all_goals split at impossible <;> cases impossible
#print axioms acceptedLanding

/-- A real step, including its EOF case, supplies the exact condition for
    the original start-of-line comment decomposition. -/
theorem acceptedComments {s w : ScannerState} {t : Option ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr s sp) (col : sp.col = 0)
    (skip : skipToContent s = .ok w) (next : scanNextToken s = .ok t) :
    ∃ mid ws finish, SSLComments sp mid ∧ mid.col = 0 ∧
      GStar SSWhite mid ws ∧ GOpt SCNbCommentText ws finish ∧
      ScannerSurfCorr w finish ∧ (finish = ws ∨ w.peek? = none) :=
  skipToContent_startOfLine_comments_prod s sp w corr col skip
    (acceptedLanding corr skip next)

#print axioms acceptedComments
end CommentLanding

namespace CommentLanding
/-- Preprocessing alone cannot certify that a landing is valid. On a real
    initial cursor the comment stops at U+0001. Dispatch then rejects it. -/
def stopExample : Bool :=
  let s := (ScannerState.mk' "#\x01").emit .streamStart
  match scanNextToken_preprocess s, scanNextToken s with
  | .ok (some (u, c)), .error (.unexpectedChar d _ _) =>
    c == '\x01' && d == c && u.offset == 1 && !isNbCharBool c
  | _, _ => false

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem preprocessAloneInsufficient : stopExample = true := by decide +kernel
#print axioms preprocessAloneInsufficient
end CommentLanding
