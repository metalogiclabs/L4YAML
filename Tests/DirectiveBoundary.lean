import L4YAML.Proofs.Serialization.TraceOf.DocBridge
import L4YAML.Proofs.Production.StructureProduction
import L4YAML.Proofs.Scanner.ScanStrictCoupling
import L4YAML.Proofs.Scanner.PendingKeySound
import L4YAML.Proofs.Scanner.ColFloor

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
#print axioms followedDirective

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

#print axioms completedDirective
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.SourceEvents L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.EventsOf (declaredHandle)

/-- On either successful scanner loop the stricter grammar recovers the
    original trace contract, including handle stability under extension. -/
theorem completedTrace (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp)
    (hpeek : sc.peek? = some '%')
    (s' : ScannerState) (hok : scanDirective sc = .ok s') {fuel : Nat}
    (done : (∃ tokens, scanLoop s' fuel = .ok tokens) ∨
            (∃ last, scanLoopFull s' fuel = .ok last)) :
    ∃ sp', ScannedDirective sp sp' ∧ ScannerSurfCorr s' sp' ∧
      (sp'.chars = [] ∨ ∃ ch rest', sp'.chars = ch :: rest' ∧ isLineBreakBool ch = true) ∧
      ∃ new : List (Positioned YamlToken),
        s'.tokens.toList = sc.tokens.toList ++ new ∧
        (∀ p, goOut new p = ([], (declaredHandle (span sp sp')).toList ++ p)) ∧
        (∀ sp'' : SurfPos, sp''.chars.length ≤ sp'.chars.length →
          declaredHandle (span sp sp'') = declaredHandle (span sp sp')) := by
  obtain ⟨a, grammar, ca, stop⟩ := completedDirective hcorr hpeek hok done
  obtain ⟨b, _, cb, _, payload⟩ := scanDirective_trace sc sp hcorr hpeek s' hok
  obtain rfl := ScannerSurfCorr_unique ca cb
  exact ⟨_, grammar, ca, stop, payload⟩

#print axioms completedTrace
end DirectiveBoundary
