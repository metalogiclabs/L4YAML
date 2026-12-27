import L4YAML.Proofs.Production.StreamContinuation
import L4YAML.Proofs.Production.StreamWidth
open L4YAML.CharPredicates
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.CouplingBridge
namespace StreamWidth

/-- Independent surface correspondences lose at most one column. -/
theorem loss (pre mid : List Char) (saved cur : Nat)
    (left : ColAt saved pre) (right : ColAt cur (pre ++ mid))
    (single : ∀ c ∈ mid, (c == '\n' || c == '\r') = false) :
    mid.length + saved ≤ cur + 1 := by
  have eq := colOf_append pre mid single
  unfold ColAt at left right
  omega

/-- A wrong acceptance requires changing the BOM convention between endpoints. -/
theorem onlyMismatch (pre mid : List Char) (saved cur : Nat)
    (left : ColAt saved pre) (right : ColAt cur (pre ++ mid))
    (single : ∀ c ∈ mid, (c == '\n' || c == '\r') = false)
    (accept : cur ≤ saved + 1024) (wrong : ¬ mid.length ≤ 1024) :
    mid.length = 1025 ∧ saved = colOf pre ∧ cur + 1 = colOf (pre ++ mid) ∧
    (pre ++ mid).head? = some '\uFEFF' := by
  have eq := colOf_append pre mid single
  obtain ⟨width, _, _⟩ := exceptionalWidth _ _ _ (loss pre mid saved cur left right single) accept wrong
  unfold ColAt at left right
  rcases right with r | ⟨bom,full,discount⟩
  · omega
  · exact ⟨width, by omega, by omega, bom⟩

theorem advanceWidth (mid rest : List Char) (s : ScannerState)
    (h : ScannerSurfCorr s ⟨mid ++ rest, s.col⟩)
    (one : ∀ c ∈ mid, (c == '\n' || c == '\r') = false) :
    ScannerSurfCorr (s.advanceN mid.length) ⟨rest, s.col + mid.length⟩ ∧
      (s.advanceN mid.length).line = s.line := by
  induction mid generalizing s with
  | nil => exact ⟨h, rfl⟩
  | cons c mid ih =>
    have pair := one c (by simp)
    simp at pair
    have more : s.offset < s.inputEnd := by
      rw [h.end_eq]
      cases h.chars_from with
      | cons _ hlt _ _ _ _ => exact hlt
    have n := advance_non_newline_corr s c (mid ++ rest) h more pair.1 pair.2
    have l : s.advance.line = s.line := by
      cases h.chars_from with
      | cons _ _ _ _ hc _ =>
        exact advance_line_non_newline s more (by rw [hc]; simp [pair.1]) (by rw [hc]; simp [pair.2])
    have eq : s.col + 1 = s.advance.col := n.col_eq
    rw [eq] at n
    obtain ⟨corr, ln⟩ := ih s.advance n (fun x hx => one x (by simp [hx]))
    have a : s.advanceN (c :: mid).length = s.advance.advanceN mid.length := rfl
    rw [a, List.length_cons, show s.col + (mid.length + 1) = s.advance.col + mid.length by omega]
    exact ⟨corr, ln.trans l⟩

/-- From an actual save to an accepted colon. The scanner can update its
    other registers while reading the key. The cursor trajectory and the
    saved position must survive until validation. -/
theorem savedToColon {s u v : ScannerState} {a p : SurfPos} (mid : List Char)
    (corr : ScannerSurfCorr s a) (consumed : a.chars = mid ++ p.chars)
    (single : ∀ c ∈ mid, (c == '\n' || c == '\r') = false)
    (allowed : s.simpleKeyAllowed = true) (fresh : s.explicitKeyLine = none)
    (kept : (scanValueClearKey u).simpleKey.pos = (saveSimpleKey s).simpleKey.pos)
    (cursor : (scanValueClearKey u).col = (s.advanceN mid.length).col)
    (live : (scanValueClearKey u).simpleKey.possible = true)
    (ctx : (scanValueClearKey u).inFlow = false ∨
      (scanValueClearKey u).isInFlowSequence = true ∧ (scanValueClearKey u).explicitKeyLine = none)
    (ok : scanValue u = .ok v) : ImplicitKeySpan a p := by
  have eq : a = ⟨mid ++ p.chars, s.col⟩ := by rw [← consumed, ← corr.col_eq]
  have width := (advanceWidth mid p.chars s (eq ▸ corr) single).1.col_eq
  apply atColon ok live ctx
  intro _
  rw [kept, cursor, ← width, consumed, List.length_append]
  simp [saveSimpleKey, allowed, fresh, ScannerState.currentPos]
  omega

#print axioms savedToColon
#print axioms save
#print axioms step
#print axioms atColon
#print axioms onlyMismatch
private lemma safe : isNsPlainSafe .blockKey 'a' := by
  change isNsChar 'a'
  unfold isNsChar isLineBreakProp isLineFeedProp isCarriageReturnProp isWhiteSpaceProp
    isSpaceProp isTabProp isPrintableProp
  decide +kernel

private lemma tailRun (n col : Nat) :
    GStar (SNbNsPlainInLineEntry .blockKey)
      ⟨List.replicate n 'a' ++ [':'], col⟩ ⟨[':'], col + n⟩ := by
  induction n generalizing col with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, show col + (n+1) = col+1+n by omega]
    exact .cons _ _ _ (.mk _ _ _ _ (.nil _) (.safe _ _ _ _ safe (by decide) (by decide))) (ih _)

def source (n : Nat) := 'a' :: (List.replicate n 'a' ++ [':'])

lemma exactSpan (n : Nat) :
    ImplicitKeySpan ⟨source n, 0⟩ ⟨[':'], 1+n⟩ ↔ n < 1024 := by
  simp [ImplicitKeySpan, source]
  omega


/-- The old surface implication fails for every overlong plain key.
    The empty white run is already sufficient to exhibit the missing premise. -/
theorem rejectedHeads (n : Nat) (long : 1024 ≤ n) :
    SNsPlainOneLine .blockKey ⟨source n,0⟩ ⟨[':'],1+n⟩ ∧
    GStar SSWhite ⟨[':'],1+n⟩ ⟨[':'],1+n⟩ ∧
    ¬ SImplicitKey ⟨source n,0⟩ ⟨[':'],1+n⟩ := by
  refine ⟨.mk _ _ _ _ (.nonIndicator _ _ _ _ safe (by unfold isIndicatorProp; decide))
    (tailRun n 1), .nil _, ?_⟩
  intro key
  have span : ImplicitKeySpan ⟨source n,0⟩ ⟨[':'],1+n⟩ := by
    cases key <;> assumption
  exact Nat.not_lt_of_ge long ((exactSpan n).mp span)

/-- No generic agreement hypothesis on the columns is required away from
    the initial BOM. Even on a BOM line only the raw-to-discounted transition
    needs to be ruled out. -/
theorem endpointSpan {u : ScannerState} {a p : SurfPos} {pre mid : List Char}
    (corr : ScannerSurfCorr u p)
    (key : u.input.toList = pre ++ a.chars) (suffix : a.chars = mid ++ p.chars)
    (line : lineBreaks pre = u.simpleKey.pos.line)
    (crlf : ¬ (pre.getLast? = some '\r' ∧ a.chars.head? = some '\n'))
    (col : ColAt u.simpleKey.pos.col pre)
    (consistent : u.input.toList.head? = some '\uFEFF' →
      u.simpleKey.pos.col = colOf pre → u.col = colOf (pre ++ mid))
    (ok : scanValueValidate u = .ok ())
    (live : u.simpleKey.possible = true)
    (ctx : u.inFlow = false ∨ u.isInFlowSequence = true ∧ u.explicitKeyLine = none) :
    ImplicitKeySpan a p := by
  obtain ⟨same, bound⟩ := validated ok live ctx
  rw [suffix, ← List.append_assoc] at key
  have info := corr.line_col _ key
  have single : ∀ c ∈ mid, (c == '\n' || c == '\r') = false := by
    intro c mem
    cases br : isLineBreakBool c with
    | false => exact br
    | true =>
      have split : ¬ (pre.getLast? = some '\r' ∧ mid.head? = some '\n') := by
        intro h
        apply crlf
        rw [suffix]
        cases mid with
        | nil => cases mem
        | cons => exact h
      have lt := lineBreaks_lt_of_break pre mid ⟨c, mem, (isLineBreak_iff c).mp br⟩ split
      have eq := info.2.2.2.1
      omega
  simp only [ImplicitKeySpan, suffix, List.length_append, Nat.add_sub_cancel]
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,raw,disc,bom⟩ := onlyMismatch pre mid _ _ col info.2.2.2.2.2 single bound bad
  have head : u.input.toList.head? = some '\uFEFF' := by
    rw [key]
    revert bom
    cases pre ++ mid with
    | nil => intro h; cases h
    | cons => intro h; exact h
  have eq := consistent head raw
  omega
#print axioms rejectedHeads
#print axioms endpointSpan

#print axioms blockAtColon

private lemma whiteRun (n col : Nat) (xs : List Char) :
    GStar SSWhite ⟨List.replicate n ' ' ++ xs, col⟩ ⟨xs, col + n⟩ := by
  induction n generalizing col with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, show col+(n+1)=col+1+n by omega]
    exact .cons _ _ _ (.space _ _) (ih _)

/-- Even a two-character nested node invalidates a width-free continuation.
    The old node, optional separation and colon premises all hold on both
    sides of the boundary. The separating spaces are part of the key. -/
theorem nestedBoundary (n : Nat) :
    ∃ a b p t, SFlowNode 0 .flowIn a b ∧ SSeparateLines 0 b p ∧
      GLit ':' p t ∧ (ImplicitKeySpan a p ↔ n ≤ 1021) := by
  let tail := [':', ' ', 'v', ']']
  let after := ' ' :: (List.replicate n ' ' ++ tail)
  refine ⟨⟨'[' :: ']' :: after,1⟩, ⟨after,3⟩, ⟨tail,4+n⟩, ⟨[' ','v',']'],4+n+1⟩,
    .content _ _ _ _ (.flowSeq _ _ _ _ (.empty _ _ _ _ _ _ (.mk _ _) (.none _) (.mk _ _))),
    .inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (whiteRun n 4 tail))), .mk _ _, ?_⟩
  simp [ImplicitKeySpan, after, tail]

theorem noWidthFreeContinuation :
    ¬ (∀ a b p t, SFlowNode 0 .flowIn a b → SSeparateLines 0 b p →
      GLit ':' p t → ImplicitKeySpan a p) := by
  intro claim
  obtain ⟨a,b,p,t,node,sep,colon,width⟩ := nestedBoundary 1022
  have := width.mp (claim a b p t node sep colon)
  omega
#print axioms nestedBoundary
#print axioms noWidthFreeContinuation
end StreamWidth

#print axioms L4YAML.Proofs.StreamContinuation.next
#print axioms L4YAML.Proofs.StreamContinuation.tail
#print axioms L4YAML.Proofs.CommentLanding.acceptedLanding
#print axioms L4YAML.Proofs.DirectiveBoundary.completedDirective
#print axioms StreamWidth.Property.width
#print axioms StreamWidth.Property.parked
#print axioms StreamWidth.Property.spanSFlowNode
