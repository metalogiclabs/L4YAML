import GrammarRenewalFlowHead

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

namespace L4YAML.Tests.Guards.NoBlockCloseAtStep
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.ScanKeyUp L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarRenewalFlowHead L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus

/-- Not one of the six constructors the scanner's source does not raise, not `fuelExhausted`, not
    `sameLineExplicitValue`; and, at `b = false`, not `trailingContentAfterDocEnd`, which `scanDocumentEnd`
    alone raises (item 899: the walk is shared, a caller answers for that one site). -/
def RaisedBut (b : Bool) : ScanError → Prop
  | .flowEndOutsideFlow .. | .mismatchedFlowClose .. | .blockScalarInFlow .. | .documentMarkerInFlow .. | .unterminatedFlowCollection .. | .duplicateTagDirective .. | .expectedToken .. | .nestingDepthExceeded .. | .multipleDocuments ..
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
elab "close_ok_type% " f:ident : term => do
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
elab "close_ok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "close_ok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "close_ok_have: no `have`"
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
macro "close_okw" : tactic => `(tactic| (
  repeat' first
    | close_ok_have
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

instance skipToContentWs_ok : close_ok_type% skipToContentWs := by
  intros; unfold skipToContentWs; close_okw
instance skipToContentLoop_ok : close_ok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> close_okw
instance skipToContent_ok : close_ok_type% skipToContent := by
  intros; unfold skipToContent; close_okw
instance parseHexEscape_ok : close_ok_type% parseHexEscape := by
  intros; unfold parseHexEscape; close_okw
instance processEscape_ok : close_ok_type% processEscape := by
  intros; unfold processEscape; close_okw
instance foldQuotedNewlines_ok : close_ok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; close_okw
instance validateTrailingContent_ok : close_ok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; close_okw
instance collectDoubleQuotedLoop_ok : close_ok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; close_okw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; close_okw
instance scanDoubleQuoted_ok : close_ok_type% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; close_okw
instance collectSingleQuotedLoop_ok : close_ok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> close_okw
instance scanSingleQuoted_ok : close_ok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; close_okw
instance collectPlainScalarLoop_ok : close_ok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> close_okw
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> close_okw
instance scanPlainScalar_ok : close_ok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; close_okw
instance scanBlockScalarConsumeNewline_ok : close_ok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; close_okw
instance scanBlockScalarBody_ok : close_ok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; close_okw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : close_ok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; close_okw
instance scanAnchorOrAlias_ok : close_ok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; close_okw
instance scanVerbatimTag_ok : close_ok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; close_okw
instance scanTag_ok : close_ok_type% scanTag := by
  intros; unfold scanTag; close_okw
instance scanYamlDirective_ok : close_ok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; close_okw
instance scanTagDirective_ok : close_ok_type% scanTagDirective := by
  intros; unfold scanTagDirective; close_okw
instance scanDirective_ok : close_ok_type% scanDirective := by
  intros; unfold scanDirective; close_okw
/-- The one site of `trailingContentAfterDocEnd`: at `b = true` only. -/
instance scanDocumentEnd_ok (s : ScannerState) : Ok true (scanDocumentEnd s) := by
  intros; unfold scanDocumentEnd; close_okw
instance scanBlockEntryValidate_ok : close_ok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; close_okw
instance scanBlockEntry_ok : close_ok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; close_okw
instance scanKeyValidate_ok : close_ok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; close_okw
instance scanKey_ok : close_ok_type% scanKey := by
  intros; unfold scanKey; close_okw
/-- `sameLineExplicitValue`'s guard, refuted by the caller (item 836): a pending `?` with no saved key,
    outside flow, is not on this line. -/
lemma scanValueValidate_ok (s : ScannerState)
    (hl : ∀ ek, s.explicitKeyLine = some ek → s.simpleKey.possible = false → s.inFlow = false →
      s.line ≠ ek) : Ok tc (scanValueValidate s) := by
  unfold scanValueValidate; close_okw
  all_goals exact absurd (by simp_all) (hl _ ‹_› (by simp_all) (by simp_all))
instance scanValueIndentTabCheck_ok : close_ok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; close_okw
instance scanValueTabCheck_ok : close_ok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; close_okw
lemma scanValue_ok (s : ScannerState) (hS : Saved s) : Ok tc (scanValue s) := by
  have := scanValueValidate_ok (tc := tc) _ (clearKey_line hS)
  unfold scanValue; close_okw
instance validateFlowClose_ok : close_ok_type% validateFlowClose := by
  intros; unfold validateFlowClose; close_okw
instance scanFlowEntry_ok : close_ok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; close_okw
instance scanNextToken_checkFlowAdjacency_ok : close_ok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; close_okw
instance scanNextToken_preprocess_ok : close_ok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; close_okw
/-- The marker dispatch calls `scanDocumentEnd` at column 0 on a `...` only: its caller answers for that call. -/
lemma scanNextToken_dispatchStructural_ok (s : ScannerState) (c : Char)
    (hD : s.col = 0 → atDocumentEnd s = true → Ok tc (scanDocumentEnd s))
    (hF : s.inFlow=true → atDocumentBoundary s=false) :
    Ok tc (scanNextToken_dispatchStructural s c) := by
  unfold scanNextToken_dispatchStructural; close_okw
  all_goals first
    | exact hD (by simp_all) (by simp_all)
    | (have hmark := hF (by simp_all)
       exact False.elim (by simp_all [atDocumentBoundary]))
lemma scanNextToken_dispatchFlowIndicators_ok (s : ScannerState) (c : Char)
    (hc : s.flowLevel=0 → ¬CloserOrComma c)
    (hm : s.flowLevel≠0 → (c=']' ∨ c='}') → s.flowStack.back?=some (c==']')) : Ok tc (scanNextToken_dispatchFlowIndicators s c) := by
  unfold scanNextToken_dispatchFlowIndicators; close_okw
  all_goals first
    | (have hz : s.flowLevel=0 := by simpa using (show (s.flowLevel == 0)=true from by assumption)
       exact False.elim (hc hz (by simp_all [CloserOrComma])))
    | (have hz : s.flowLevel≠0 := by simpa using (show ¬(s.flowLevel == 0)=true from by assumption)
       have hh : c=']' ∨ c='}' := by simp_all
       have htop := hm hz hh
       exact False.elim (by simp_all))
lemma scanNextToken_dispatchBlockIndicators_ok (s : ScannerState) (c : Char) (hS : Saved s) :
    Ok tc (scanNextToken_dispatchBlockIndicators s c) := by
  have := scanValue_ok (tc := tc) s hS
  unfold scanNextToken_dispatchBlockIndicators; close_okw
instance validateAliasClose_ok : close_ok_type% validateAliasClose := by
  intros; unfold validateAliasClose; close_okw
lemma scanNextToken_dispatchContent_ok (s : ScannerState) (c : Char)
    (hS : s.inFlow=true → ¬(c='|' ∨ c='>')) : Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent; close_okw
  all_goals exact False.elim (hS (by simp_all) (by simp_all))
instance scanNextToken_checkFlowValueIndent_ok : close_ok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; close_okw
instance scanLoop_checkFlowValueIndent_ok : close_ok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; close_okw
instance scanNextToken_checkNoPendingDirectives_ok : close_ok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; close_okw
instance scanNextToken_checkBareDocument_ok : close_ok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; close_okw
instance scanNextToken_checkDanglingNode_ok : close_ok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; close_okw
instance scanLoop_checkDanglingNode_ok : close_ok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; close_okw
instance scanNextToken_checkAdjacentValue_ok : close_ok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; close_okw
/-- One step from a `KeyUp` state: the `:` dispatch reads a `Saved` one. -/
lemma scanNextToken_ok (s : ScannerState) (hK : KeyUp s)
    (hD : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → p.col = 0 → atDocumentEnd p = true →
      Ok tc (scanDocumentEnd p))
    (hC : ∀ p c, scanNextToken_preprocess s = .ok (some (p,c)) → p.flowLevel=0 → ¬CloserOrComma c)
    (hM : ∀ p c, scanNextToken_preprocess s = .ok (some (p,c)) → p.flowLevel≠0 →
        (c=']' ∨ c='}') → p.flowStack.back?=some (c==']'))
    (hS : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → ¬(c='|' ∨ c='>'))
    (hF : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → atDocumentBoundary p=false) : Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => close_okw
  | some p =>
    obtain ⟨s2, c⟩ := p
    have := scanNextToken_dispatchBlockIndicators_ok (tc := tc) _ c (saved_dispatch hr hK).2
    have := scanNextToken_dispatchStructural_ok s2 c (hD s2 c hr) (hF s2 c hr)
    have hclose : Ok tc (scanNextToken_dispatchFlowIndicators (adOf s2) c) :=
      scanNextToken_dispatchFlowIndicators_ok _ _ (fun hz => hC s2 c hr (by rwa [adOf_flowLevel] at hz))
        (fun hz hc => by
          have hstack : (adOf s2).flowStack=s2.flowStack := by unfold adOf; split <;> rfl
          rw [hstack]
          exact hM s2 c hr (by rwa [adOf_flowLevel] at hz) hc)
    have hcontent : Ok tc (scanNextToken_dispatchContent (adOf s2) c) :=
      scanNextToken_dispatchContent_ok _ _ (fun hz => hS s2 c hr (by
        unfold adOf at hz; split at hz <;> exact hz))
    close_okw



/-- The original leaf 16 uses the universal reached-source cursor to
    exclude exactly the three native outside-flow punctuation guards. -/
theorem leaf16_universal : ScansAt 16 := by
  intro i e hs he hm
  obtain ⟨s,path,h⟩ := refusal_local hs
  rcases h with h|⟨h,hend⟩
  · have hC : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
        p.flowLevel=0 → ¬CloserOrComma c := by
      intro p c hp hz
      have hz' : s.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp] at hz
      exact no_block_closer hm path hz' hp
    have hM : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
        p.flowLevel≠0 → (c=']' ∨ c='}') → p.flowStack.back?=some (c==']') := by
      intro p c hp hz hc
      have hz' : s.flowLevel≠0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp] at hz
      exact correct_native_closer hm path hz' hp hc
    have hS : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → ¬(c='|' ∨ c='>') := by
      intro p c hp hf
      have hz : s.flowLevel≠0 := by
        have he := preprocess_preserves_flowLevel _ _ _ hp
        simp [ScannerState.inFlow] at hf
        omega
      exact no_flow_block_scalar hm path hz hp
    have hF : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → atDocumentBoundary p=false := by
      intro p c hp hf
      have hz : s.flowLevel≠0 := by
        have he := preprocess_preserves_flowLevel _ _ _ hp
        simp [ScannerState.inFlow] at hf
        omega
      exact no_flow_marker hm path hz hp
    have hr := (scanNextToken_ok (tc:=true) s
      (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).2 (fun _ _ _ _ _ => inferInstance) hC hM hS hF).ok e h
    have hn : e.ctorIdx≠16 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
    exact hn he
  · rcases hend with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,hh⟩|⟨_,_,_,hh⟩
    · exact (Nat.ne_of_beq_eq_false rfl : (ScanError.unterminatedFlowCollection '[' s.line).ctorIdx ≠ 16) he
    · exact (Nat.ne_of_beq_eq_false rfl : (ScanError.directiveWithoutDocument s.line).ctorIdx ≠ 16) he
    · have hr := (scanLoop_checkDanglingNode_ok (tc:=true) s).ok e hh
      have hn : e.ctorIdx≠16 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
      exact hn he
    · have hr := (scanLoop_checkFlowValueIndent_ok (tc:=true) s).ok e hh
      have hn : e.ctorIdx≠16 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
      exact hn he

theorem leaf17_universal : ScansAt 17 := by
  intro i e hs he hm
  obtain ⟨s,path,h⟩ := refusal_local hs
  rcases h with h|⟨h,hend⟩
  · have hC : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
        p.flowLevel=0 → ¬CloserOrComma c := by
      intro p c hp hz
      have hz' : s.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp] at hz
      exact no_block_closer hm path hz' hp
    have hM : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
        p.flowLevel≠0 → (c=']' ∨ c='}') → p.flowStack.back?=some (c==']') := by
      intro p c hp hz hc
      have hz' : s.flowLevel≠0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp] at hz
      exact correct_native_closer hm path hz' hp hc
    have hS : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → ¬(c='|' ∨ c='>') := by
      intro p c hp hf
      have hz : s.flowLevel≠0 := by
        have he := preprocess_preserves_flowLevel _ _ _ hp
        simp [ScannerState.inFlow] at hf
        omega
      exact no_flow_block_scalar hm path hz hp
    have hF : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → atDocumentBoundary p=false := by
      intro p c hp hf
      have hz : s.flowLevel≠0 := by
        have he := preprocess_preserves_flowLevel _ _ _ hp
        simp [ScannerState.inFlow] at hf
        omega
      exact no_flow_marker hm path hz hp
    have hr := (scanNextToken_ok (tc:=true) s
      (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).2 (fun _ _ _ _ _ => inferInstance) hC hM hS hF).ok e h
    have hn : e.ctorIdx≠17 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
    exact hn he
  · rcases hend with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,hh⟩|⟨_,_,_,hh⟩
    · exact (Nat.ne_of_beq_eq_false rfl : (ScanError.unterminatedFlowCollection '[' s.line).ctorIdx ≠ 17) he
    · exact (Nat.ne_of_beq_eq_false rfl : (ScanError.directiveWithoutDocument s.line).ctorIdx ≠ 17) he
    · have hr := (scanLoop_checkDanglingNode_ok (tc:=true) s).ok e hh
      have hn : e.ctorIdx≠17 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
      exact hn he
    · have hr := (scanLoop_checkFlowValueIndent_ok (tc:=true) s).ok e hh
      have hn : e.ctorIdx≠17 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
      exact hn he

theorem leaf18_universal : ScansAt 18 := by
  intro i e hs he hm
  obtain ⟨s,path,h⟩ := refusal_local hs
  rcases h with h|⟨h,hend⟩
  · have hC : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
        p.flowLevel=0 → ¬CloserOrComma c := by
      intro p c hp hz
      have hz' : s.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp] at hz
      exact no_block_closer hm path hz' hp
    have hM : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
        p.flowLevel≠0 → (c=']' ∨ c='}') → p.flowStack.back?=some (c==']') := by
      intro p c hp hz hc
      have hz' : s.flowLevel≠0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp] at hz
      exact correct_native_closer hm path hz' hp hc
    have hS : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → ¬(c='|' ∨ c='>') := by
      intro p c hp hf
      have hz : s.flowLevel≠0 := by
        have he := preprocess_preserves_flowLevel _ _ _ hp
        simp [ScannerState.inFlow] at hf
        omega
      exact no_flow_block_scalar hm path hz hp
    have hF : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → atDocumentBoundary p=false := by
      intro p c hp hf
      have hz : s.flowLevel≠0 := by
        have he := preprocess_preserves_flowLevel _ _ _ hp
        simp [ScannerState.inFlow] at hf
        omega
      exact no_flow_marker hm path hz hp
    have hr := (scanNextToken_ok (tc:=true) s
      (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).2 (fun _ _ _ _ _ => inferInstance) hC hM hS hF).ok e h
    have hn : e.ctorIdx≠18 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
    exact hn he
  · rcases hend with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,hh⟩|⟨_,_,_,hh⟩
    · exact (Nat.ne_of_beq_eq_false rfl : (ScanError.unterminatedFlowCollection '[' s.line).ctorIdx ≠ 18) he
    · exact (Nat.ne_of_beq_eq_false rfl : (ScanError.directiveWithoutDocument s.line).ctorIdx ≠ 18) he
    · have hr := (scanLoop_checkDanglingNode_ok (tc:=true) s).ok e hh
      have hn : e.ctorIdx≠18 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
      exact hn he
    · have hr := (scanLoop_checkFlowValueIndent_ok (tc:=true) s).ok e hh
      have hn : e.ctorIdx≠18 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
      exact hn he

theorem leaf21_universal : ScansAt 21 := by
  intro i e hs he hm
  obtain ⟨s,path,h⟩ := refusal_local hs
  rcases h with h|⟨h,hend⟩
  · have hC : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
        p.flowLevel=0 → ¬CloserOrComma c := by
      intro p c hp hz
      have hz' : s.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp] at hz
      exact no_block_closer hm path hz' hp
    have hM : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
        p.flowLevel≠0 → (c=']' ∨ c='}') → p.flowStack.back?=some (c==']') := by
      intro p c hp hz hc
      have hz' : s.flowLevel≠0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp] at hz
      exact correct_native_closer hm path hz' hp hc
    have hS : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → ¬(c='|' ∨ c='>') := by
      intro p c hp hf
      have hz : s.flowLevel≠0 := by
        have he := preprocess_preserves_flowLevel _ _ _ hp
        simp [ScannerState.inFlow] at hf
        omega
      exact no_flow_block_scalar hm path hz hp
    have hF : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → atDocumentBoundary p=false := by
      intro p c hp hf
      have hz : s.flowLevel≠0 := by
        have he := preprocess_preserves_flowLevel _ _ _ hp
        simp [ScannerState.inFlow] at hf
        omega
      exact no_flow_marker hm path hz hp
    have hr := (scanNextToken_ok (tc:=true) s
      (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).2 (fun _ _ _ _ _ => inferInstance) hC hM hS hF).ok e h
    have hn : e.ctorIdx≠21 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
    exact hn he
  · rcases hend with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,hh⟩|⟨_,_,_,hh⟩
    · exact (Nat.ne_of_beq_eq_false rfl : (ScanError.unterminatedFlowCollection '[' s.line).ctorIdx ≠ 21) he
    · exact (Nat.ne_of_beq_eq_false rfl : (ScanError.directiveWithoutDocument s.line).ctorIdx ≠ 21) he
    · have hr := (scanLoop_checkDanglingNode_ok (tc:=true) s).ok e hh
      have hn : e.ctorIdx≠21 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
      exact hn he
    · have hr := (scanLoop_checkFlowValueIndent_ok (tc:=true) s).ok e hh
      have hn : e.ctorIdx≠21 := by cases e <;> first | exact hr.elim | exact Nat.ne_of_beq_eq_false rfl
      exact hn he

#print axioms leaf16_universal
#print axioms leaf17_universal
#print axioms leaf18_universal
#print axioms leaf21_universal
#print axioms scanNextToken_ok
end L4YAML.Tests.Guards.NoBlockCloseAtStep
