import GrammarRenewalScalarAccept
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.BlockScalarAcceptAtStep

/-- The block scalar source stop excludes the original indentation mismatch. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .blockScalarIndentMismatch .. => False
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
elab "bsok_type% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[(← getLocalDeclFromUserName `tc).toExpr, mkAppN (mkConst c) xs])

lemma propErr_raised (c : Char) (s : ScannerState) (r : Except ScanError ScannerState) :
    RaisedBut tc (propertyScanErr c s r) := by
  unfold propertyScanErr; split <;> exact True.intro

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "bsok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "bsok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "bsok_have: no `have`"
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
macro "bsokw" : tactic => `(tactic| (
  repeat' first
    | bsok_have
    | (with_reducible exact ok_ok _)
    | (with_reducible exact ok_pure _)
    | ((with_reducible refine ok_err ?_) <;> first | exact True.intro | exact propErr_raised _ _ _)
    | ((with_reducible refine ok_throw ?_) <;> first | exact True.intro | exact rfl)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply ok_bind)
    | intro _
    | split))

instance skipToContentWs_ok : bsok_type% skipToContentWs := by
  intros; unfold skipToContentWs; bsokw
instance skipToContentLoop_ok : bsok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> bsokw
instance skipToContent_ok : bsok_type% skipToContent := by
  intros; unfold skipToContent; bsokw
instance foldQuotedNewlines_ok : bsok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; bsokw
instance validateTrailingContent_ok : bsok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; bsokw
instance collectPlainScalarLoop_ok : bsok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> bsokw
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> bsokw
instance scanPlainScalar_ok : bsok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; bsokw
instance parseHexEscape_ok : bsok_type% parseHexEscape := by
  intros; unfold parseHexEscape; bsokw
instance processEscape_ok : bsok_type% processEscape := by
  intros; unfold processEscape; bsokw
instance collectDoubleQuotedLoop_ok : bsok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; bsokw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; bsokw
instance scanDoubleQuoted_ok : bsok_type% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; bsokw
instance collectSingleQuotedLoop_ok : bsok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> bsokw
instance scanSingleQuoted_ok : bsok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; bsokw
instance scanAnchorOrAlias_ok : bsok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; bsokw
instance scanVerbatimTag_ok : bsok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; bsokw
instance scanTag_ok : bsok_type% scanTag := by
  intros; unfold scanTag; bsokw
instance scanYamlDirective_ok : bsok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; bsokw
instance scanTagDirective_ok : bsok_type% scanTagDirective := by
  intros; unfold scanTagDirective; bsokw
instance scanDirective_ok : bsok_type% scanDirective := by
  intros; unfold scanDirective; bsokw
instance scanDocumentEnd_ok : bsok_type% scanDocumentEnd := by
  intros; unfold scanDocumentEnd; bsokw
instance scanBlockEntryValidate_ok : bsok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; bsokw
instance scanBlockEntry_ok : bsok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; bsokw
instance scanKeyValidate_ok : bsok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; bsokw
instance scanKey_ok : bsok_type% scanKey := by
  intros; unfold scanKey; bsokw
instance scanValueValidate_ok : bsok_type% scanValueValidate := by
  intros; unfold scanValueValidate; bsokw
instance scanValueIndentTabCheck_ok : bsok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; bsokw
instance scanValueTabCheck_ok : bsok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; bsokw
instance scanValue_ok : bsok_type% scanValue := by
  intros; unfold scanValue; bsokw
instance validateFlowClose_ok : bsok_type% validateFlowClose := by
  intros; unfold validateFlowClose; bsokw
instance scanFlowEntry_ok : bsok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; bsokw
instance scanNextToken_checkFlowAdjacency_ok : bsok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; bsokw
instance scanNextToken_preprocess_ok : bsok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; bsokw
instance scanNextToken_dispatchStructural_ok : bsok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; bsokw
instance scanNextToken_dispatchFlowIndicators_ok : bsok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; bsokw
instance scanNextToken_dispatchBlockIndicators_ok : bsok_type% scanNextToken_dispatchBlockIndicators := by
  intros; unfold scanNextToken_dispatchBlockIndicators; bsokw
instance validateAliasClose_ok : bsok_type% validateAliasClose := by
  intros; unfold validateAliasClose; bsokw
lemma content_ok (s : ScannerState) (c : Char)
    (hscalar : c='|' ∨ c='>' → Ok tc (scanBlockScalar s)) : Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent; bsokw
  all_goals apply hscalar; simp_all

instance scanNextToken_checkFlowValueIndent_ok : bsok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; bsokw
instance scanLoop_checkFlowValueIndent_ok : bsok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; bsokw
instance scanNextToken_checkNoPendingDirectives_ok : bsok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; bsokw
instance scanNextToken_checkBareDocument_ok : bsok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; bsokw
instance scanNextToken_checkDanglingNode_ok : bsok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; bsokw
instance scanLoop_checkDanglingNode_ok : bsok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; bsokw
instance scanNextToken_checkAdjacentValue_ok : bsok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; bsokw

open L4YAML.Tests.Guards.GrammarRenewalScalarAccept
open L4YAML.Tests.Guards.GrammarRenewalScalarHeader

lemma step_ok {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s) :
    Ok true (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => bsokw
  | some p =>
    obtain ⟨s2,c⟩ := p
    have hcontent : Ok true (scanNextToken_dispatchContent (adOf s2) c) := by
      apply content_ok
      intro hc
      obtain ⟨t,ht⟩ := native_scalar_accept hm path hr hc
      rw [ht]; exact ok_ok _
    bsokw

lemma marker_end {s : ScannerState} {e : ScanError} (h : EndError s e) : RaisedBut false e := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,he⟩ | ⟨_,_,_,he⟩
  · exact True.intro
  · exact True.intro
  · exact (scanLoop_checkDanglingNode_ok (tc:=false) s).ok e he
  · exact (scanLoop_checkFlowValueIndent_ok (tc:=false) s).ok e he

theorem leaf40_universal : ScansAt 40 := by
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
  have hn : e.ctorIdx≠40 := by cases e <;> first | exact hsafe.elim | exact Nat.ne_of_beq_eq_false rfl
  exact hn he

#print axioms leaf40_universal
end L4YAML.Tests.Guards.BlockScalarAcceptAtStep
