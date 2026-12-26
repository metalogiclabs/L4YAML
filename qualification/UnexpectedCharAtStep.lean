import GrammarDispatchChoice
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.UnexpectedCharAtStep

/-- A legal source action cannot fall through every native dispatch arm. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .unexpectedChar .. => False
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
elab "ucok_type% " f:ident : term => do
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
elab "ucok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "ucok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "ucok_have: no `have`"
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
macro "ucokw" : tactic => `(tactic| (
  repeat' first
    | ucok_have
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

instance skipToContentWs_ok : ucok_type% skipToContentWs := by
  intros; unfold skipToContentWs; ucokw
instance skipToContentLoop_ok : ucok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> ucokw
instance skipToContent_ok : ucok_type% skipToContent := by
  intros; unfold skipToContent; ucokw
instance foldQuotedNewlines_ok : ucok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; ucokw
instance validateTrailingContent_ok : ucok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; ucokw
instance collectPlainScalarLoop_ok : ucok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> ucokw
  all_goals try simp (config := { zetaDelta := true }) only [] at * <;> ucokw
instance scanPlainScalar_ok : ucok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; ucokw
instance parseHexEscape_ok : ucok_type% parseHexEscape := by
  intros; unfold parseHexEscape; ucokw
instance processEscape_ok : ucok_type% processEscape := by
  intros; unfold processEscape; ucokw
instance collectDoubleQuotedLoop_ok : ucok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; ucokw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; ucokw
instance scanDoubleQuoted_ok : ucok_type% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; ucokw
instance collectSingleQuotedLoop_ok : ucok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> ucokw
instance scanSingleQuoted_ok : ucok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; ucokw
instance scanBlockScalarConsumeNewline_ok : ucok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; ucokw
instance scanBlockScalarBody_ok : ucok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; ucokw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : ucok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; ucokw
instance scanAnchorOrAlias_ok : ucok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; ucokw
instance scanVerbatimTag_ok : ucok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; ucokw
instance scanTag_ok : ucok_type% scanTag := by
  intros; unfold scanTag; ucokw
instance scanYamlDirective_ok : ucok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; ucokw
instance scanTagDirective_ok : ucok_type% scanTagDirective := by
  intros; unfold scanTagDirective; ucokw
instance scanDirective_ok : ucok_type% scanDirective := by
  intros; unfold scanDirective; ucokw
instance scanDocumentEnd_ok : ucok_type% scanDocumentEnd := by
  intros; unfold scanDocumentEnd; ucokw
instance scanBlockEntryValidate_ok : ucok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; ucokw
instance scanBlockEntry_ok : ucok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; ucokw
instance scanKeyValidate_ok : ucok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; ucokw
instance scanKey_ok : ucok_type% scanKey := by
  intros; unfold scanKey; ucokw
instance scanValueValidate_ok : ucok_type% scanValueValidate := by
  intros; unfold scanValueValidate; ucokw
instance scanValueIndentTabCheck_ok : ucok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; ucokw
instance scanValueTabCheck_ok : ucok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; ucokw
instance scanValue_ok : ucok_type% scanValue := by
  intros; unfold scanValue; ucokw
instance validateFlowClose_ok : ucok_type% validateFlowClose := by
  intros; unfold validateFlowClose; ucokw
instance scanFlowEntry_ok : ucok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; ucokw
instance scanNextToken_checkFlowAdjacency_ok : ucok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; ucokw
instance scanNextToken_preprocess_ok : ucok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; ucokw
instance scanNextToken_dispatchStructural_ok : ucok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; ucokw
instance scanNextToken_dispatchFlowIndicators_ok : ucok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; ucokw
instance scanNextToken_dispatchBlockIndicators_ok : ucok_type% scanNextToken_dispatchBlockIndicators := by
  intros; unfold scanNextToken_dispatchBlockIndicators; ucokw
instance validateAliasClose_ok : ucok_type% validateAliasClose := by
  intros; unfold validateAliasClose; ucokw
lemma content_head_ok (s : ScannerState) (c : Char)
    (h : c='&' ∨ c='*' ∨ c='!' ∨ c='|' ∨ c='>' ∨ c='"' ∨ c='\'' ∨
      canStartPlainScalarBool c (s.peekAt? 1) s.inFlow=true) :
    Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent
  simp only [bind,Except.bind,pure,Except.pure]
  ucokw
  all_goals rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;> simp_all
instance scanNextToken_checkFlowValueIndent_ok : ucok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; ucokw
instance scanLoop_checkFlowValueIndent_ok : ucok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; ucokw
instance scanNextToken_checkNoPendingDirectives_ok : ucok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; ucokw
instance scanNextToken_checkBareDocument_ok : ucok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; ucokw
instance scanNextToken_checkDanglingNode_ok : ucok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; ucokw
instance scanLoop_checkDanglingNode_ok : ucok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; ucokw
instance scanNextToken_checkAdjacentValue_ok : ucok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; ucokw


open L4YAML.Tests.Guards.GrammarDispatchChoice
open L4YAML.Tests.Guards.GrammarLayoutStreamRun (member_preprocess_nonhash)

lemma step_ok {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s) :
    Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => ucokw
  | some p =>
    obtain ⟨s2,c⟩ := p
    have hchoice := member_nonhash_choice hm path hr (member_preprocess_nonhash hm path hr)
    refine ok_bind inferInstance fun _ => ?_
    refine ok_bind inferInstance fun _ => ?_
    refine ok_bind_eq inferInstance fun r hr1 => ?_
    cases r with
    | some t => exact ok_pure _
    | none =>
      refine ok_bind inferInstance fun _ => ?_
      refine ok_bind inferInstance fun _ => ?_
      refine ok_bind_eq inferInstance fun r hr2 => ?_
      cases r with
      | some t => exact ok_pure _
      | none =>
        refine ok_bind_eq inferInstance fun r hr3 => ?_
        cases r with
        | some t => exact ok_pure _
        | none =>
          refine ok_bind inferInstance fun _ => ?_
          cases hchoice with
          | structural h => exact (h hr1).elim
          | flow h => exact (h hr2).elim
          | block h => exact (h hr3).elim
          | content h =>
            refine ok_bind (content_head_ok (adOf s2) c h) fun t => ?_
            exact ok_pure _

lemma end_safe {s : ScannerState} {e : ScanError} (h : EndError s e) : RaisedBut false e := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,he⟩ | ⟨_,_,_,he⟩
  · exact True.intro
  · exact True.intro
  · exact (scanLoop_checkDanglingNode_ok (tc:=false) s).ok e he
  · exact (scanLoop_checkFlowValueIndent_ok (tc:=false) s).ok e he

theorem leaf1_universal : ScansAt 1 := by
  intro i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : RaisedBut false e := by
    rcases hsite with hx|⟨_,hend⟩
    · exact (step_ok hm path).ok e hx
    · exact end_safe hend
  have hn : e.ctorIdx≠1 := by cases e <;> first | exact hsafe.elim | exact Nat.ne_of_beq_eq_false rfl
  exact hn he
#print axioms leaf1_universal
end L4YAML.Tests.Guards.UnexpectedCharAtStep
