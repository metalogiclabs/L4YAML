import GrammarBlockColonLine

namespace L4YAML.Tests.Guards.ColonLineAtStep
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.ScanKeyUp L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarRenewalFlowHead L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus

/-- Not one of the six constructors the scanner's source does not raise, not `fuelExhausted`, not
    `sameLineExplicitValue`; and, at `b = false`, not `trailingContentAfterDocEnd`, which `scanDocumentEnd`
    alone raises (item 899: the walk is shared, a caller answers for that one site). -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .invalidImplicitKey .. => False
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
elab "colon_ok_type% " f:ident : term => do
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
elab "colon_ok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "colon_ok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "colon_ok_have: no `have`"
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
macro "colon_okw" : tactic => `(tactic| (
  repeat' first
    | colon_ok_have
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

instance skipToContentWs_ok : colon_ok_type% skipToContentWs := by
  intros; unfold skipToContentWs; colon_okw
instance skipToContentLoop_ok : colon_ok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> colon_okw
instance skipToContent_ok : colon_ok_type% skipToContent := by
  intros; unfold skipToContent; colon_okw
instance parseHexEscape_ok : colon_ok_type% parseHexEscape := by
  intros; unfold parseHexEscape; colon_okw
instance processEscape_ok : colon_ok_type% processEscape := by
  intros; unfold processEscape; colon_okw
instance foldQuotedNewlines_ok : colon_ok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; colon_okw
instance validateTrailingContent_ok : colon_ok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; colon_okw
instance collectDoubleQuotedLoop_ok : colon_ok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; colon_okw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; colon_okw
instance scanDoubleQuoted_ok : colon_ok_type% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; colon_okw
instance collectSingleQuotedLoop_ok : colon_ok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> colon_okw
instance scanSingleQuoted_ok : colon_ok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; colon_okw
instance collectPlainScalarLoop_ok : colon_ok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> colon_okw
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> colon_okw
instance scanPlainScalar_ok : colon_ok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; colon_okw
instance scanBlockScalarConsumeNewline_ok : colon_ok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; colon_okw
instance scanBlockScalarBody_ok : colon_ok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; colon_okw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : colon_ok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; colon_okw
instance scanAnchorOrAlias_ok : colon_ok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; colon_okw
instance scanVerbatimTag_ok : colon_ok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; colon_okw
instance scanTag_ok : colon_ok_type% scanTag := by
  intros; unfold scanTag; colon_okw
instance scanYamlDirective_ok : colon_ok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; colon_okw
instance scanTagDirective_ok : colon_ok_type% scanTagDirective := by
  intros; unfold scanTagDirective; colon_okw
instance scanDirective_ok : colon_ok_type% scanDirective := by
  intros; unfold scanDirective; colon_okw
/-- The one site of `trailingContentAfterDocEnd`: at `b = true` only. -/
instance scanDocumentEnd_ok (s : ScannerState) : Ok tc (scanDocumentEnd s) := by
  intros; unfold scanDocumentEnd; colon_okw
instance scanBlockEntryValidate_ok : colon_ok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; colon_okw
instance scanBlockEntry_ok : colon_ok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; colon_okw
instance scanKeyValidate_ok : colon_ok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; colon_okw
instance scanKey_ok : colon_ok_type% scanKey := by
  intros; unfold scanKey; colon_okw
lemma scanValueValidate_ok (s : ScannerState)
    (hline : s.simpleKey.possible=true → s.simpleKey.pos.line=s.line) : Ok tc (scanValueValidate s) := by
  unfold scanValueValidate
  colon_okw
  all_goals have hl := hline (by simp_all); simp_all

instance scanValueIndentTabCheck_ok : colon_ok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; colon_okw
instance scanValueTabCheck_ok : colon_ok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; colon_okw
lemma scanValue_ok (s : ScannerState)
    (hv : Ok tc (scanValueValidate (scanValueClearKey s))) : Ok tc (scanValue s) := by
  unfold scanValue
  colon_okw
instance validateFlowClose_ok : colon_ok_type% validateFlowClose := by
  intros; unfold validateFlowClose; colon_okw
instance scanFlowEntry_ok : colon_ok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; colon_okw
instance scanNextToken_checkFlowAdjacency_ok : colon_ok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; colon_okw
instance scanNextToken_preprocess_ok : colon_ok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; colon_okw
instance scanNextToken_dispatchStructural_ok : colon_ok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; colon_okw
instance scanNextToken_dispatchFlowIndicators_ok : colon_ok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; colon_okw
lemma scanNextToken_dispatchBlockIndicators_ok (s : ScannerState) (c : Char)
    (hv : c=':' → isValueCandidate s=true → Ok tc (scanValueValidate (scanValueClearKey s))) :
    Ok tc (scanNextToken_dispatchBlockIndicators s c) := by
  unfold scanNextToken_dispatchBlockIndicators
  colon_okw
  all_goals exact scanValue_ok _ (hv (by simp_all) (by simp_all))
instance validateAliasClose_ok : colon_ok_type% validateAliasClose := by
  intros; unfold validateAliasClose; colon_okw
instance scanNextToken_dispatchContent_ok : colon_ok_type% scanNextToken_dispatchContent := by
  intros; unfold scanNextToken_dispatchContent; colon_okw
instance scanNextToken_checkFlowValueIndent_ok : colon_ok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; colon_okw
instance scanLoop_checkFlowValueIndent_ok : colon_ok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; colon_okw
instance scanNextToken_checkNoPendingDirectives_ok : colon_ok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; colon_okw
instance scanNextToken_checkBareDocument_ok : colon_ok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; colon_okw
instance scanNextToken_checkDanglingNode_ok : colon_ok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; colon_okw
instance scanLoop_checkDanglingNode_ok : colon_ok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; colon_okw
instance scanNextToken_checkAdjacentValue_ok : colon_ok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; colon_okw
open L4YAML.Tests.Guards.GrammarBlockColonLine
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere

lemma step_ok {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s) :
    Ok true (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => colon_okw
  | some p =>
    obtain ⟨s2,c⟩ := p
    have hv : c=':' → isValueCandidate (adOf s2)=true →
        Ok true (scanValueValidate (scanValueClearKey (adOf s2))) := by
      intro hc hs
      subst c
      by_cases hz : s.flowLevel=0
      · have hl := native_block_colon_line hm path hz hr hs
        have hfields := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields (adOf s2)
        apply scanValueValidate_ok
        intro hposs
        have hk := clearKey_possible hposs
        rw [hk,hfields.2.2.2.2.2.1]
        exact hl
      · have h := native_flow_colon_ready hm path hz hr hs
        rw [h]; exact ok_ok _
    have := scanNextToken_dispatchBlockIndicators_ok (tc:=true) _ c hv
    colon_okw

theorem leaf35_universal : ScansAt 35 := by
  intro i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : RaisedBut true e := by
    rcases hsite with hx|⟨_,hend⟩
    · exact (step_ok hm path).ok e hx
    · rcases hend with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,hh⟩ | ⟨_,_,_,hh⟩
      · trivial
      · trivial
      · exact (scanLoop_checkDanglingNode_ok (tc:=true) s).ok e hh
      · exact (scanLoop_checkFlowValueIndent_ok (tc:=true) s).ok e hh
  have hn : e.ctorIdx≠35 := by cases e <;> first | exact hsafe.elim | exact Nat.ne_of_beq_eq_false rfl
  exact hn he

#print axioms leaf35_universal
end L4YAML.Tests.Guards.ColonLineAtStep
