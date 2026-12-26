import Tests.Guards.Proofs.ScanKeyUp

/- Specialize the ScanRaised call walk at four grammar-controlled error sites. -/
namespace L4YAML.Tests.Guards.StreamGuardWalk
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.ScanKeyUp L4YAML.Proofs.FlowSync

structure Guard (s : ScannerState) (c : Char) : Prop where
  depth : c=']' ∨ c='}' ∨ c=',' → s.flowLevel≠0
  seq : c=']' → s.flowStack.back?=some true
  map : c='}' → s.flowStack.back?=some false
  scalar : s.inFlow=true → c≠'|' ∧ c≠'>'
  marker : s.inFlow=true → s.col=0 → atDocumentStart s=false ∧ atDocumentEnd s=false

def RaisedBut (b : Bool) : ScanError → Prop
  | .emptyAnchorName .. | .emptyVerbatimTagURI .. | .unterminatedVerbatimTag ..
  | .flowEndOutsideFlow .. | .mismatchedFlowClose .. | .blockScalarInFlow .. | .documentMarkerInFlow ..
  | .unterminatedFlowCollection .. | .duplicateTagDirective .. | .expectedToken .. | .nestingDepthExceeded .. | .multipleDocuments ..
  | .duplicateAnchor .. | .undeclaredTagHandle .. | .fuelExhausted .. | .sameLineExplicitValue .. => False
  | .trailingContentAfterDocEnd .. => b = true
  | _ => True

/-- The constructors `scan` returns at most. -/
abbrev Raised : ScanError → Prop := RaisedBut true

/-- Every error of `r` is `RaisedBut b`.  A class, so the walk finds a callee's lemma by instance. -/
class Ok (b : Bool) {α : Type} (r : Except ScanError α) : Prop where
  ok : ∀ e, r = .error e → RaisedBut b e

variable {tc : Bool}

lemma ok_ok {α : Type} (a : α) : Ok tc (Except.ok a : Except ScanError α) := ⟨fun _ h => by cases h⟩
lemma ok_pure {α : Type} (a : α) : Ok tc (pure a : Except ScanError α) := ok_ok a
lemma ok_bind {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Ok tc f) (hg : ∀ a, Ok tc (g a)) : Ok tc (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a).ok e h
lemma ok_bind_eq {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Ok tc f) (hg : ∀ a, f = .ok a → Ok tc (g a)) : Ok tc (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a rfl).ok e h
lemma ok_err {α : Type} {e : ScanError} (h : RaisedBut tc e) : Ok tc (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => by cases h'; exact h⟩
lemma ok_throw {α : Type} {e : ScanError} (h : RaisedBut tc e) : Ok tc (throw e : Except ScanError α) := ok_err h
lemma ok_of_eq {α β : Type} {r : Except ScanError α} {e : ScanError} (h : r = .error e) (hr : Ok tc r) :
    Ok tc (Except.error e : Except ScanError β) := ok_err (hr.ok e h)

open Lean Elab Term Meta in
elab "streamType% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[(← getLocalDeclFromUserName `tc).toExpr, mkAppN (mkConst c) xs])

lemma autoLoop_raised (fuel : Nat) : ∀ (probe : ScannerState) (a b m ie : Nat) (e : ScanError),
    (autoDetectBlockScalarIndentLoop probe a b m fuel ie).2.2.2 = some e → RaisedBut tc e := by
  induction fuel with
  | zero => intro probe a b m ie e h; unfold autoDetectBlockScalarIndentLoop at h; split at h <;> cases h
  | succ n ih =>
    intro probe a b m ie e h
    unfold autoDetectBlockScalarIndentLoop at h
    dsimp only at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact True.intro) | exact ih _ _ _ _ _ _ h

lemma auto_raised {s : ScannerState} {m ie : Nat} {e : ScanError}
    (h : (autoDetectBlockScalarIndent s m ie).2 = some e) : RaisedBut tc e := by
  unfold autoDetectBlockScalarIndent at h
  exact autoLoop_raised _ _ _ _ _ _ _ h

lemma propErr_raised (c : Char) (s : ScannerState) (r : Except ScanError ScannerState) :
    RaisedBut tc (propertyScanErr c s r) := by
  unfold propertyScanErr; split <;> exact True.intro

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "streamHave" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "streamHave: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "streamHave: no `have`"
  let isJp ← forallTelescope t fun xs r => pure (xs.size > 0 && r.isAppOf ``Except)
  unless isJp do
    return [← g.replaceTargetDefEq (mkApp okf (b.instantiate1 v))]
  let hT ← forallTelescope t fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[tgt.getArg! 0, (mkAppN v xs).headBeta])
  let g1 ← mkFreshExprSyntheticOpaqueMVar hT
  let newT ← withLocalDeclD n t fun jp => do
    let hjpT ← forallTelescope t fun xs _ => do mkForallFVars xs (← mkAppM ``Ok #[tgt.getArg! 0, mkAppN jp xs])
    mkForallFVars #[jp] (← mkArrow hjpT (mkApp okf (b.instantiate1 jp)))
  let g2 ← mkFreshExprSyntheticOpaqueMVar newT
  g.assign (mkApp2 g2 v g1)
  return [g1.mvarId!, g2.mvarId!]

/-- One step per shape of the term under `Ok`, to the end: a result, a bind, a branch, a callee. -/
macro "streamWalk" : tactic => `(tactic| (
  repeat' first
    | streamHave
    | (with_reducible exact ok_ok _)
    | (with_reducible exact ok_pure _)
    | ((with_reducible refine ok_err ?_) <;> first | exact True.intro | exact auto_raised ‹_› | exact propErr_raised _ _ _)
    | ((with_reducible refine ok_throw ?_) <;> first | exact True.intro | exact rfl)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply ok_bind)
    | intro _
    | split))

instance skipToContentWs_ok : streamType% skipToContentWs := by
  intros; unfold skipToContentWs; streamWalk
instance skipToContentLoop_ok : streamType% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> streamWalk
instance skipToContent_ok : streamType% skipToContent := by
  intros; unfold skipToContent; streamWalk
instance parseHexEscape_ok : streamType% parseHexEscape := by
  intros; unfold parseHexEscape; streamWalk
instance processEscape_ok : streamType% processEscape := by
  intros; unfold processEscape; streamWalk
instance foldQuotedNewlines_ok : streamType% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; streamWalk
instance validateTrailingContent_ok : streamType% validateTrailingContent := by
  intros; unfold validateTrailingContent; streamWalk
instance collectDoubleQuotedLoop_ok : streamType% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; streamWalk
  | succ n ih => intros; unfold collectDoubleQuotedLoop; streamWalk
instance scanDoubleQuoted_ok : streamType% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; streamWalk
instance collectSingleQuotedLoop_ok : streamType% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> streamWalk
instance scanSingleQuoted_ok : streamType% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; streamWalk
instance collectPlainScalarLoop_ok : streamType% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> streamWalk
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> streamWalk
instance scanPlainScalar_ok : streamType% scanPlainScalar := by
  intros; unfold scanPlainScalar; streamWalk
instance scanBlockScalarConsumeNewline_ok : streamType% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; streamWalk
instance scanBlockScalarBody_ok : streamType% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; streamWalk
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : streamType% scanBlockScalar := by
  intros; unfold scanBlockScalar; streamWalk
instance scanYamlDirective_ok : streamType% scanYamlDirective := by
  intros; unfold scanYamlDirective; streamWalk
instance scanTagDirective_ok : streamType% scanTagDirective := by
  intros; unfold scanTagDirective; streamWalk
instance scanDirective_ok : streamType% scanDirective := by
  intros; unfold scanDirective; streamWalk
/-- The one site of `trailingContentAfterDocEnd`: at `b = true` only. -/
instance scanDocumentEnd_ok (s : ScannerState) : Ok true (scanDocumentEnd s) := by
  intros; unfold scanDocumentEnd; streamWalk
instance scanBlockEntryValidate_ok : streamType% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; streamWalk
instance scanBlockEntry_ok : streamType% scanBlockEntry := by
  intros; unfold scanBlockEntry; streamWalk
instance scanKeyValidate_ok : streamType% scanKeyValidate := by
  intros; unfold scanKeyValidate; streamWalk
instance scanKey_ok : streamType% scanKey := by
  intros; unfold scanKey; streamWalk
/-- `sameLineExplicitValue`'s guard, refuted by the caller (item 836): a pending `?` with no saved key,
    outside flow, is not on this line. -/
lemma scanValueValidate_ok (s : ScannerState)
    (hl : ∀ ek, s.explicitKeyLine = some ek → s.simpleKey.possible = false → s.inFlow = false →
      s.line ≠ ek) : Ok tc (scanValueValidate s) := by
  unfold scanValueValidate; streamWalk
  all_goals exact absurd (by simp_all) (hl _ ‹_› (by simp_all) (by simp_all))
instance scanValueIndentTabCheck_ok : streamType% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; streamWalk
instance scanValueTabCheck_ok : streamType% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; streamWalk
lemma scanValue_ok (s : ScannerState) (hS : Saved s) : Ok tc (scanValue s) := by
  have := scanValueValidate_ok (tc := tc) _ (clearKey_line hS)
  unfold scanValue; streamWalk
instance validateFlowClose_ok : streamType% validateFlowClose := by
  intros; unfold validateFlowClose; streamWalk
instance scanFlowEntry_ok : streamType% scanFlowEntry := by
  intros; unfold scanFlowEntry; streamWalk
instance scanNextToken_checkFlowAdjacency_ok : streamType% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; streamWalk
instance scanNextToken_preprocess_ok : streamType% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; streamWalk
/-- The marker dispatch calls `scanDocumentEnd` at column 0 on a `...` only: its caller answers for that call. -/
lemma scanNextToken_dispatchStructural_ok (s : ScannerState) (c : Char)
    (g : Guard s c) (hD : s.col = 0 → atDocumentEnd s = true → Ok tc (scanDocumentEnd s)) :
    Ok tc (scanNextToken_dispatchStructural s c) := by
  unfold scanNextToken_dispatchStructural; streamWalk
  all_goals first | exact hD (by simp_all) (by simp_all) | skip
  all_goals have hm := g.marker; simp_all
lemma flow_ok (s : ScannerState) (c : Char) (g : Guard s c) : Ok tc (scanNextToken_dispatchFlowIndicators s c) := by
  obtain ⟨hd,hs,hm,_,_⟩ := g
  unfold scanNextToken_dispatchFlowIndicators; streamWalk
  all_goals simp_all
lemma scanNextToken_dispatchBlockIndicators_ok (s : ScannerState) (c : Char) (hS : Saved s) :
    Ok tc (scanNextToken_dispatchBlockIndicators s c) := by
  have := scanValue_ok (tc := tc) s hS
  unfold scanNextToken_dispatchBlockIndicators; streamWalk
instance validateAliasClose_ok : streamType% validateAliasClose := by
  intros; unfold validateAliasClose; streamWalk
structure Lex (s : ScannerState) (c : Char) : Prop where
  anchor : c='&' → ∃ t, scanAnchorOrAlias s true=.ok t
  alias : c='*' → ∃ t, scanAnchorOrAlias s false=.ok t
  tag : c='!' → ∃ t, scanTag s=.ok t

lemma ok_success {r : Except ScanError ScannerState} (h : ∃ t, r=.ok t) : Ok tc r := by
  obtain ⟨t,he⟩ := h
  rw [he]; exact ok_ok _

lemma content_ok (s : ScannerState) (c : Char) (g : Guard s c) (lex : Lex s c) : Ok tc (scanNextToken_dispatchContent s c) := by
  have hn := g.scalar
  unfold scanNextToken_dispatchContent; streamWalk
  all_goals first
    | exact ok_success (lex.anchor (by simp_all))
    | exact ok_success (lex.alias (by simp_all))
    | exact ok_success (lex.tag (by simp_all))
    | simp_all
instance scanNextToken_checkFlowValueIndent_ok : streamType% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; streamWalk
instance scanLoop_checkFlowValueIndent_ok : streamType% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; streamWalk
instance scanNextToken_checkNoPendingDirectives_ok : streamType% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; streamWalk
instance scanNextToken_checkBareDocument_ok : streamType% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; streamWalk
instance scanNextToken_checkDanglingNode_ok : streamType% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; streamWalk
instance scanLoop_checkDanglingNode_ok : streamType% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; streamWalk
instance scanNextToken_checkAdjacentValue_ok : streamType% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; streamWalk
/-- One step from a `KeyUp` state: the `:` dispatch reads a `Saved` one. -/
lemma scanNextToken_ok (s : ScannerState) (hK : KeyUp s)
    (hg : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → Guard p c)
    (hl : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
      Lex (if p.allowDirectives then {p with allowDirectives:=false, documentEverStarted:=true} else p) c)
    (hD : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → p.col = 0 → atDocumentEnd p = true →
      Ok tc (scanDocumentEnd p)) : Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => streamWalk
  | some p =>
    obtain ⟨s2, c⟩ := p
    have := scanNextToken_dispatchBlockIndicators_ok (tc := tc) _ c (saved_dispatch hr hK).2
    have g := hg s2 c hr
    have := scanNextToken_dispatchStructural_ok s2 c g (hD s2 c hr)
    let p := if s2.allowDirectives then { s2 with allowDirectives := false, documentEverStarted := true } else s2
    have gp : Guard p c := by
      unfold p
      split
      · exact ⟨g.depth,g.seq,g.map,g.scalar,g.marker⟩
      · exact g
    have hf := flow_ok (tc:=tc) p c gp
    have hc := content_ok (tc:=tc) p c gp (hl s2 c hr)
    unfold p at hf hc
    streamWalk

#print axioms scanNextToken_ok
end L4YAML.Tests.Guards.StreamGuardWalk
