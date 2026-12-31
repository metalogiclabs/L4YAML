import GrammarLayoutPlainFloor
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.ScalarFloorAtStep

/-- A continuation-line refusal requires a scalar to cross its source-owned floor. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .underIndentedScalar .. => False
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
elab "sfok_type% " f:ident : term => do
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
elab "sfok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "sfok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "sfok_have: no `have`"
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
macro "sfokw" : tactic => `(tactic| (
  repeat' first
    | sfok_have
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

instance skipToContentWs_ok : sfok_type% skipToContentWs := by
  intros; unfold skipToContentWs; sfokw
instance skipToContentLoop_ok : sfok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> sfokw
instance skipToContent_ok : sfok_type% skipToContent := by
  intros; unfold skipToContent; sfokw
instance foldQuotedNewlines_ok : sfok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; sfokw
instance validateTrailingContent_ok : sfok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; sfokw
lemma block_plain_loop_ok (s : ScannerState) (content spaces : String) (fuel ci ie : Nat) :
    Ok tc (collectPlainScalarLoop s content spaces fuel false ci ie) := by
  induction fuel generalizing s content spaces with
  | zero => unfold collectPlainScalarLoop; sfokw
  | succ fuel ih =>
    unfold collectPlainScalarLoop; sfokw
    all_goals contradiction

lemma block_plain_ok (s : ScannerState) (h : s.inFlow=false) : Ok tc (scanPlainScalar s) := by
  unfold scanPlainScalar; simp only [h]; sfokw
  all_goals exact block_plain_loop_ok _ _ _ _ _ _

instance scanBlockScalarConsumeNewline_ok : sfok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; sfokw
instance scanBlockScalarBody_ok : sfok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; sfokw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : sfok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; sfokw
instance scanAnchorOrAlias_ok : sfok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; sfokw
instance scanVerbatimTag_ok : sfok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; sfokw
instance scanTag_ok : sfok_type% scanTag := by
  intros; unfold scanTag; sfokw
instance scanYamlDirective_ok : sfok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; sfokw
instance scanTagDirective_ok : sfok_type% scanTagDirective := by
  intros; unfold scanTagDirective; sfokw
instance scanDirective_ok : sfok_type% scanDirective := by
  intros; unfold scanDirective; sfokw
instance scanDocumentEnd_ok : sfok_type% scanDocumentEnd := by
  intros; unfold scanDocumentEnd; sfokw
instance scanBlockEntryValidate_ok : sfok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; sfokw
instance scanBlockEntry_ok : sfok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; sfokw
instance scanKeyValidate_ok : sfok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; sfokw
instance scanKey_ok : sfok_type% scanKey := by
  intros; unfold scanKey; sfokw
instance scanValueValidate_ok : sfok_type% scanValueValidate := by
  intros; unfold scanValueValidate; sfokw
instance scanValueIndentTabCheck_ok : sfok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; sfokw
instance scanValueTabCheck_ok : sfok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; sfokw
instance scanValue_ok : sfok_type% scanValue := by
  intros; unfold scanValue; sfokw
instance validateFlowClose_ok : sfok_type% validateFlowClose := by
  intros; unfold validateFlowClose; sfokw
instance scanFlowEntry_ok : sfok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; sfokw
instance scanNextToken_checkFlowAdjacency_ok : sfok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; sfokw
instance scanNextToken_preprocess_ok : sfok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; sfokw
instance scanNextToken_dispatchStructural_ok : sfok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; sfokw
instance scanNextToken_dispatchFlowIndicators_ok : sfok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; sfokw
instance scanNextToken_dispatchBlockIndicators_ok : sfok_type% scanNextToken_dispatchBlockIndicators := by
  intros; unfold scanNextToken_dispatchBlockIndicators; sfokw
instance validateAliasClose_ok : sfok_type% validateAliasClose := by
  intros; unfold validateAliasClose; sfokw
lemma nonquoteContent_ok (s : ScannerState) (c : Char) (hc : c ≠ '"') (hs : c≠'\'')
    (hplain : canStartPlainScalarBool c (s.peekAt? 1) s.inFlow=true → Ok tc (scanPlainScalar s)) :
    Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent; sfokw
  all_goals first | simp_all | exact hplain (by assumption)
instance scanNextToken_checkFlowValueIndent_ok : sfok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; sfokw
instance scanLoop_checkFlowValueIndent_ok : sfok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; sfokw
instance scanNextToken_checkNoPendingDirectives_ok : sfok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; sfokw
instance scanNextToken_checkBareDocument_ok : sfok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; sfokw
instance scanNextToken_checkDanglingNode_ok : sfok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; sfokw
instance scanLoop_checkDanglingNode_ok : sfok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; sfokw
instance scanNextToken_checkAdjacentValue_ok : sfok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; sfokw


open L4YAML.Tests.Guards.GrammarLayoutQuoteFloor (member_quote_safe)
open L4YAML.Tests.Guards.GrammarLayoutPlainFloor (member_flow_plain_accept)
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.CharPredicates

lemma content_ok {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none) :
    Ok tc (scanNextToken_dispatchContent (adOf p) c) := by
  by_cases hq : c='"' ∨ c='\''
  · refine ⟨fun e he => ?_⟩
    have hn := (member_quote_safe hm path hp hq e he).1
    cases e <;> first | exact True.intro | exact (hn rfl).elim
  · have hd : c≠'"' := fun h => hq (.inl h)
    have hs : c≠'\'' := fun h => hq (.inr h)
    by_cases hflow : s.inFlow=true
    · by_cases hcan : canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow=true
      · obtain ⟨t,ht⟩ := member_flow_plain_accept hm path hflow hp hb hcan
        rw [ht]; exact ok_ok _
      · exact nonquoteContent_ok _ _ hd hs (fun he => (hcan he).elim)
    · have hp0 : (adOf p).inFlow=false := by
        have he := preprocess_preserves_flowLevel _ _ _ hp
        unfold adOf; split <;> simp [ScannerState.inFlow,he] at *
        all_goals simp_all
      exact nonquoteContent_ok _ _ hd hs fun _ => block_plain_ok _ hp0

lemma step_ok {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s) :
    Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => sfokw
  | some p =>
    obtain ⟨s2,c⟩ := p
    refine ok_bind inferInstance fun _ => ?_
    refine ok_bind inferInstance fun _ => ?_
    refine ok_bind inferInstance fun r => ?_
    cases r with
    | some t => exact ok_pure _
    | none =>
      refine ok_bind inferInstance fun _ => ?_
      refine ok_bind inferInstance fun _ => ?_
      refine ok_bind inferInstance fun r => ?_
      cases r with
      | some t => exact ok_pure _
      | none =>
        refine ok_bind_eq inferInstance fun r hb => ?_
        cases r with
        | some t => exact ok_pure _
        | none =>
          refine ok_bind inferInstance fun _ => ?_
          refine ok_bind (content_ok hm path hr hb) fun t => ?_
          exact ok_pure _

lemma end_safe {s : ScannerState} {e : ScanError} (h : EndError s e) : RaisedBut false e := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,he⟩ | ⟨_,_,_,he⟩
  · exact True.intro
  · exact True.intro
  · exact (scanLoop_checkDanglingNode_ok (tc:=false) s).ok e he
  · exact (scanLoop_checkFlowValueIndent_ok (tc:=false) s).ok e he

theorem leaf20_universal : ScansAt 20 := by
  intro i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : RaisedBut false e := by
    rcases hsite with hx|⟨_,hend⟩
    · exact (step_ok hm path).ok e hx
    · exact end_safe hend
  have hn : e.ctorIdx≠20 := by cases e <;> first | exact hsafe.elim | exact Nat.ne_of_beq_eq_false rfl
  exact hn he
#print axioms leaf20_universal
end L4YAML.Tests.Guards.ScalarFloorAtStep
