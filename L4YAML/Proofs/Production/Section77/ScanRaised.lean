module
public import L4YAML.Proofs.Production.Section77.ScanKeyUp

@[expose] public section

/-!
# The constructors `scan` returns (items 788, 792, 836)

`ScanError` has 47 constructors; `scan` returns 39 of them at most.  `raised` proves it: an error of
`scan` is not `duplicateTagDirective`, `expectedToken`, `nestingDepthExceeded`, `multipleDocuments`,
`duplicateAnchor` or `undeclaredTagHandle`, which the scanner's source does not raise; not
`fuelExhausted`, which the loop raises at fuel 0 only: each step advances the offset and `scan` gives
more fuel than the input has bytes; and not `sameLineExplicitValue`, whose guard in
`scanValueValidate` no reached state passes (`ScanKeyUp`).  The proof walks every function of the
scanner that returns `Except ScanError`, one lemma each, by the same tactic; the loop's lemma is by
induction on the fuel, and the path from the loop to `scanValueValidate` carries the state's fact.
-/

namespace L4YAML.Tests.Guards.ScanRaised
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.ScanKeyUp L4YAML.Proofs.FlowSync

/-- Not one of the six constructors the scanner's source does not raise, not `fuelExhausted`, not
    `sameLineExplicitValue`; and, at `b = false`, not `trailingContentAfterDocEnd`, which `scanDocumentEnd`
    alone raises (item 899: the walk is shared, a caller answers for that one site). -/
def RaisedBut (b : Bool) : ScanError → Prop
  | .duplicateTagDirective .. | .expectedToken .. | .nestingDepthExceeded .. | .multipleDocuments ..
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
elab "scan_ok_type% " f:ident : term => do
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
elab "scan_ok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "scan_ok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "scan_ok_have: no `have`"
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
macro "scan_okw" : tactic => `(tactic| (
  repeat' first
    | scan_ok_have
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

instance skipToContentWs_ok : scan_ok_type% skipToContentWs := by
  intros; unfold skipToContentWs; scan_okw
instance skipToContentLoop_ok : scan_ok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> scan_okw
instance skipToContent_ok : scan_ok_type% skipToContent := by
  intros; unfold skipToContent; scan_okw
instance parseHexEscape_ok : scan_ok_type% parseHexEscape := by
  intros; unfold parseHexEscape; scan_okw
instance processEscape_ok : scan_ok_type% processEscape := by
  intros; unfold processEscape; scan_okw
instance foldQuotedNewlines_ok : scan_ok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; scan_okw
instance validateTrailingContent_ok : scan_ok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; scan_okw
instance collectDoubleQuotedLoop_ok : scan_ok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; scan_okw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; scan_okw
instance scanDoubleQuoted_ok : scan_ok_type% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; scan_okw
instance collectSingleQuotedLoop_ok : scan_ok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> scan_okw
instance scanSingleQuoted_ok : scan_ok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; scan_okw
instance collectPlainScalarLoop_ok : scan_ok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> scan_okw
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> scan_okw
instance scanPlainScalar_ok : scan_ok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; scan_okw
instance scanBlockScalarConsumeNewline_ok : scan_ok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; scan_okw
instance scanBlockScalarBody_ok : scan_ok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; scan_okw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : scan_ok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; scan_okw
instance scanAnchorOrAlias_ok : scan_ok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; scan_okw
instance scanVerbatimTag_ok : scan_ok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; scan_okw
instance scanTag_ok : scan_ok_type% scanTag := by
  intros; unfold scanTag; scan_okw
instance scanYamlDirective_ok : scan_ok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; scan_okw
instance scanTagDirective_ok : scan_ok_type% scanTagDirective := by
  intros; unfold scanTagDirective; scan_okw
instance scanDirective_ok : scan_ok_type% scanDirective := by
  intros; unfold scanDirective; scan_okw
/-- The one site of `trailingContentAfterDocEnd`: at `b = true` only. -/
instance scanDocumentEnd_ok (s : ScannerState) : Ok true (scanDocumentEnd s) := by
  intros; unfold scanDocumentEnd; scan_okw
instance scanBlockEntryValidate_ok : scan_ok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; scan_okw
instance scanBlockEntry_ok : scan_ok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; scan_okw
instance scanKeyValidate_ok : scan_ok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; scan_okw
instance scanKey_ok : scan_ok_type% scanKey := by
  intros; unfold scanKey; scan_okw
/-- `sameLineExplicitValue`'s guard, refuted by the caller (item 836): a pending `?` with no saved key,
    outside flow, is not on this line. -/
lemma scanValueValidate_ok (s : ScannerState)
    (hl : ∀ ek, s.explicitKeyLine = some ek → s.simpleKey.possible = false → s.inFlow = false →
      s.line ≠ ek) : Ok tc (scanValueValidate s) := by
  unfold scanValueValidate; scan_okw
  all_goals exact absurd (by simp_all) (hl _ ‹_› (by simp_all) (by simp_all))
instance scanValueIndentTabCheck_ok : scan_ok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; scan_okw
instance scanValueTabCheck_ok : scan_ok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; scan_okw
lemma scanValue_ok (s : ScannerState) (hS : Saved s) : Ok tc (scanValue s) := by
  have := scanValueValidate_ok (tc := tc) _ (clearKey_line hS)
  unfold scanValue; scan_okw
instance validateFlowClose_ok : scan_ok_type% validateFlowClose := by
  intros; unfold validateFlowClose; scan_okw
instance scanFlowEntry_ok : scan_ok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; scan_okw
instance scanNextToken_checkFlowAdjacency_ok : scan_ok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; scan_okw
instance scanNextToken_preprocess_ok : scan_ok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; scan_okw
/-- The marker dispatch calls `scanDocumentEnd` at column 0 on a `...` only: its caller answers for that call. -/
lemma scanNextToken_dispatchStructural_ok (s : ScannerState) (c : Char)
    (hD : s.col = 0 → atDocumentEnd s = true → Ok tc (scanDocumentEnd s)) :
    Ok tc (scanNextToken_dispatchStructural s c) := by
  unfold scanNextToken_dispatchStructural; scan_okw
  all_goals exact hD (by simp_all) (by simp_all)
instance scanNextToken_dispatchFlowIndicators_ok : scan_ok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; scan_okw
lemma scanNextToken_dispatchBlockIndicators_ok (s : ScannerState) (c : Char) (hS : Saved s) :
    Ok tc (scanNextToken_dispatchBlockIndicators s c) := by
  have := scanValue_ok (tc := tc) s hS
  unfold scanNextToken_dispatchBlockIndicators; scan_okw
instance validateAliasClose_ok : scan_ok_type% validateAliasClose := by
  intros; unfold validateAliasClose; scan_okw
instance scanNextToken_dispatchContent_ok : scan_ok_type% scanNextToken_dispatchContent := by
  intros; unfold scanNextToken_dispatchContent; scan_okw
instance scanNextToken_checkFlowValueIndent_ok : scan_ok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; scan_okw
instance scanLoop_checkFlowValueIndent_ok : scan_ok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; scan_okw
instance scanNextToken_checkNoPendingDirectives_ok : scan_ok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; scan_okw
instance scanNextToken_checkBareDocument_ok : scan_ok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; scan_okw
instance scanNextToken_checkDanglingNode_ok : scan_ok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; scan_okw
instance scanLoop_checkDanglingNode_ok : scan_ok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; scan_okw
instance scanNextToken_checkAdjacentValue_ok : scan_ok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; scan_okw
/-- One step from a `KeyUp` state: the `:` dispatch reads a `Saved` one. -/
lemma scanNextToken_ok (s : ScannerState) (hK : KeyUp s)
    (hD : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → p.col = 0 → atDocumentEnd p = true →
      Ok tc (scanDocumentEnd p)) : Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => scan_okw
  | some p =>
    obtain ⟨s2, c⟩ := p
    have := scanNextToken_dispatchBlockIndicators_ok (tc := tc) _ c (saved_dispatch hr hK).2
    have := scanNextToken_dispatchStructural_ok s2 c (hD s2 c hr)
    scan_okw
open L4YAML.Proofs.ScannerBound in
/-- The loop on a state within its input, with more fuel than bytes left: each step advances.  `I` is what
    the caller keeps along the steps to answer for `scanDocumentEnd`'s calls (`hD`). -/
lemma scanLoop_ok {I : ScannerState → Prop} (hI : ∀ s t, I s → scanNextToken s = .ok (some t) → I t)
    (hD : ∀ s p c, I s → scanNextToken_preprocess s = .ok (some (p, c)) → p.col = 0 → atDocumentEnd p = true →
      Ok tc (scanDocumentEnd p)) : ∀ (fuel : Nat) (s : ScannerState), I s → BoundInv s s → FlowSync s → KeyUp s →
    s.inputEnd = s.input.utf8ByteSize → s.inputEnd - s.offset < fuel → Ok tc (scanLoop s fuel)
  | 0, _, _, _, _, _, _, hf => by omega
  | fuel + 1, s, hi, hb, hF, hK, he, hf => by
    unfold scanLoop
    cases hn : scanNextToken s with
    | error e => exact ok_of_eq hn (scanNextToken_ok s hK fun p c => hD s p c hi)
    | ok r =>
      cases r with
      | none => dsimp only; scan_okw
      | some s' =>
        have hp := L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress s s' hn
        have hb' := scanNextToken_preserves_bound_full s s' hn hb he
        have hle := hb'.offset_le
        have hie := hb'.inputEnd_eq
        exact scanLoop_ok hI hD fuel s' (hI s s' hi hn) ⟨hb'.offset_le, rfl, rfl, hb'.isValid⟩
          (FlowSync_scanNextToken s s' hF hn) (keyUp_step hF hK hn)
          (by rw [hb'.inputEnd_eq, hb'.input_eq]; exact he) (by omega)

open L4YAML.Proofs.ScannerBound L4YAML.Proofs.Serialization.TraceOf.StreamBridge in
/-- `scan` is the loop from `scanSeed`; `I` holds there and along the steps. -/
lemma scan_ok' {I : ScannerState → Prop} (input : String) (h0 : I (scanSeed input))
    (hI : ∀ s t, I s → scanNextToken s = .ok (some t) → I t)
    (hD : ∀ s p c, I s → scanNextToken_preprocess s = .ok (some (p, c)) → p.col = 0 → atDocumentEnd p = true →
      Ok tc (scanDocumentEnd p)) : Ok tc (scan input) := by
  have h0' : BoundInv ((ScannerState.mk' input).emit .streamStart) ((ScannerState.mk' input).emit .streamStart) :=
    ⟨Nat.zero_le _, rfl, rfl, L4YAML.Proofs.ScannerLoopInvariant.isValid_at_zero _⟩
  have hb : BoundInv ((ScannerState.mk' input).emit .streamStart)
      ((ScannerState.mk' input).emit .streamStart).consumeBOM :=
    fieldUpdate_BoundInv _ _ (advance_BoundInv _ h0' rfl) rfl rfl rfl
  unfold scan
  unfold scanSeed at h0
  dsimp only at h0 ⊢
  split at h0
  · rename_i hp; simp only [hp]
    exact scanLoop_ok hI hD _ _ h0 ⟨hb.offset_le, rfl, rfl, hb.isValid⟩
      (FlowSync.consumeBOM _ (FlowSync.emit _ _ (FlowSync_mk' input))) (keyUp_seed_bom input)
      (by rw [hb.inputEnd_eq, hb.input_eq]; rfl)
      (by rw [hb.inputEnd_eq]; show input.utf8ByteSize - _ < _; omega)
  · split
    · rename_i hn _ hp; exact absurd hp (hn)
    · exact scanLoop_ok hI hD _ _ h0 h0' (FlowSync.emit _ _ (FlowSync_mk' input)) (keyUp_seed input) rfl
        (by show input.utf8ByteSize - _ < _; omega)

instance scan_ok (input : String) : Ok true (scan input) :=
  scan_ok' (I := fun _ => True) input trivial (fun _ _ _ _ => trivial) fun _ _ _ _ _ _ _ => inferInstance

lemma raised {input : String} {e : ScanError} (h : scan input = .error e) : Raised e :=
  (scan_ok input).ok e h


/-- Item 836, for every input: `scan` does not refuse with `sameLineExplicitValue`. -/
lemma scan_ne_sameLineExplicitValue (input : String) (line col : Nat) :
    scan input ≠ .error (.sameLineExplicitValue line col) :=
  fun h => raised h
end L4YAML.Tests.Guards.ScanRaised
