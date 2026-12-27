module

public import L4YAML.Proofs.Production.PreprocessProduction
public import L4YAML.Proofs.Production.StructureProduction
public import L4YAML.Proofs.Scanner.ScanStrictCoupling
public import L4YAML.Proofs.Scanner.PendingKeySound
public import L4YAML.Proofs.Scanner.ColFloor

@[expose] public section Blanket

namespace L4YAML.Proofs

section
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

end CommentLanding

open L4YAML L4YAML.Scanner L4YAML.CharPredicates L4YAML.Surface
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StructureProduction
open L4YAML.Proofs.ScanStrictCoupling
open L4YAML.Proofs.ScannerCorrectness
namespace DirectiveBoundary
private lemma fixedPeek {s u : ScannerState} {c d : Char}
    (pk : s.peek? = some c) (bad : isNbCharBool c = false) (br : isLineBreakBool c = false)
    (ok : scanNextToken_preprocess s = .ok (some (u,d))) : d = c := by
  have ws : isWhiteSpaceBool c = false := by
    simp [isWhiteSpaceBool, isSpaceBool, isTabBool]
    constructor <;> intro h <;> subst c <;> exact absurd bad (by decide)
  have cm : isCommentBool c = false := by
    simp [isCommentBool]
    intro h; subst c; exact absurd bad (by decide)
  have pk' := preprocess_peek_eq _ _ _ ok
  unfold scanNextToken_preprocess at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · cases ok
  rename_i t skip
  have et := L4YAML.Proofs.ColFloor.skipToContent_id_of_content skip pk ws cm br
  subst t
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

private lemma nextRejects {s t : ScannerState} {sp : SurfPos} {c : Char}
    (corr : ScannerSurfCorr s sp) (dp : s.directivesPresent = true)
    (pk : s.peek? = some c) (bad : isNbCharBool c = false) (br : isLineBreakBool c = false)
    (next : scanNextToken s = .ok (some t)) : False := by
  have n1 : c ≠ '-' := by intro h; subst c; exact absurd bad (by decide)
  have n2 : c ≠ '.' := by intro h; subst c; exact absurd bad (by decide)
  have n3 : c ≠ '%' := by intro h; subst c; exact absurd bad (by decide)
  unfold scanNextToken at next
  simp only [bind, Except.bind, pure, Except.pure] at next
  split at next
  · cases next
  rename_i x hx
  cases x with
  | none => cases next
  | some pair =>
    obtain ⟨u,d⟩ := pair
    have eq := fixedPeek pk bad br hx
    subst d
    have dp' := (preprocess_some_directivesPresent hx).trans dp
    obtain ⟨a,ha⟩ := scanNextToken_preprocess_corr _ _ corr _ _ hx
    obtain ⟨r,hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars u a c ha (preprocess_peek_eq _ _ _ hx)
    have z := peekAt_zero_corr u a ha c r hr
    have st : atDocumentStart u = false := by simp [atDocumentStart,z,n1]
    have en : atDocumentEnd u = false := by simp [atDocumentEnd,z,n2]
    simp [scanNextToken_dispatchStructural, scanNextToken_checkNoPendingDirectives,
      dp', st, en, n3, pure, Except.pure] at next
    repeat' split at next
    all_goals cases next
    rename_i impossible
    split at impossible <;> cases impossible

/-- A successful following step recovers the line boundary required for [82]. -/
theorem followedDirective {s u t : ScannerState} {sp : SurfPos}
    (corr : ScannerSurfCorr s sp) (pk : s.peek? = some '%')
    (hd : scanDirective s = .ok u) (next : scanNextToken u = .ok (some t)) :
    ∃ a, ScannedDirective sp a ∧ ScannerSurfCorr u a ∧
      (a.chars = [] ∨ ∃ c r, a.chars = c :: r ∧ isLineBreakBool c = true) := by
  obtain ⟨a,h,ca,stop⟩ := scanDirective_prod _ _ corr pk _ hd
  refine ⟨a,h,ca,?_⟩
  rcases stop with he | ⟨c,r,hr,bad⟩
  · exact .inl he
  refine .inr ⟨c,r,hr,?_⟩
  have hc : u.peek? = some c := by rw [peek_eq_head_of_corr ca,hr]; rfl
  cases hb : isLineBreakBool c with
  | true => rfl
  | false => exact (nextRejects ca (scanDirective_directivesPresent hd) hc bad hb next).elim

/-- No extra input restriction is required. Both successful forms of the
    actual scanner loop must take a real step after a pending directive. -/
theorem completedDirective {s u : ScannerState} {sp : SurfPos} {fuel : Nat}
    (corr : ScannerSurfCorr s sp) (pk : s.peek? = some '%')
    (hd : scanDirective s = .ok u)
    (done : (∃ tokens, scanLoop u fuel = .ok tokens) ∨
            (∃ last, scanLoopFull u fuel = .ok last)) :
    ∃ a, ScannedDirective sp a ∧ ScannerSurfCorr u a ∧
      (a.chars = [] ∨ ∃ c r, a.chars = c :: r ∧ isLineBreakBool c = true) := by
  have dp := scanDirective_directivesPresent hd
  cases fuel with
  | zero => simp [scanLoop, scanLoopFull] at done
  | succ fuel =>
    cases step : scanNextToken u with
    | error e => simp [scanLoop, scanLoopFull, step] at done
    | ok x =>
      cases x with
      | some t => exact followedDirective corr pk hd step
      | none =>
        by_cases fl : u.flowLevel > 0 <;>
          simp [scanLoop, scanLoopFull, step, dp, fl] at done

end DirectiveBoundary
end

namespace StreamContinuation
open L4YAML.Scanner
def Complete (s : ScannerState) : Prop :=
  ∃ fuel, (∃ tokens, scanLoop s fuel = .ok tokens) ∨
    (∃ last, scanLoopFull s fuel = .ok last)

theorem next {s : ScannerState} (ok : Complete s) :
    ∃ t, scanNextToken s = .ok t := by
  obtain ⟨fuel, h⟩ := ok
  cases fuel with
  | zero => simp [scanLoop, scanLoopFull] at h
  | succ k =>
    cases hs : scanNextToken s with
    | ok t => exact ⟨t, rfl⟩
    | error e => simp [scanLoop, scanLoopFull, hs] at h

theorem tail {s t : ScannerState} (ok : Complete s) (step : scanNextToken s = .ok (some t)) :
    Complete t := by
  obtain ⟨fuel, h⟩ := ok
  cases fuel with
  | zero => simp [scanLoop, scanLoopFull] at h
  | succ k =>
    refine ⟨k, ?_⟩
    simpa only [scanLoop, scanLoopFull, step, bind, Except.bind] using h
class CanStep (s : ScannerState) : Prop where
  done : ∃ t, scanNextToken s = .ok t
class CanFinish (s : ScannerState) : Prop where
  done : Complete s
end StreamContinuation

end L4YAML.Proofs
end Blanket
