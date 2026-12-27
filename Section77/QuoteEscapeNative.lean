import Tests.Guards.Proofs.ScanRaised
import Tests.Guards.Proofs.OwedHere
import RefusalLocal
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.QuoteEscapeNative

-- Reuses the structural proof-walk pattern in Tests.Guards.Proofs.ScanRaised,
-- specializing the safety predicate to the four escape error constructors.
/-- Escape refusal constructors 3–6 occur only in the double-quoted path. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .unterminatedEscape .. | .unknownEscape .. | .invalidHexEscape .. | .unicodeOutOfRange .. => False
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
elab "qok_type% " f:ident : term => do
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
  unfold propertyScanErr; (repeat' split) <;> exact True.intro

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "qok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "qok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "qok_have: no `have`"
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
macro "qokw" : tactic => `(tactic| (
  repeat' first
    | qok_have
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

instance skipToContentWs_ok : qok_type% skipToContentWs := by
  intros; unfold skipToContentWs; qokw
instance skipToContentLoop_ok : qok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> qokw
instance skipToContent_ok : qok_type% skipToContent := by
  intros; unfold skipToContent; qokw
instance foldQuotedNewlines_ok : qok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; qokw
instance validateTrailingContent_ok : qok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; qokw
instance collectSingleQuotedLoop_ok : qok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> qokw
instance scanSingleQuoted_ok : qok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; qokw
instance collectPlainScalarLoop_ok : qok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> qokw
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> qokw
instance scanPlainScalar_ok : qok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; qokw
instance scanBlockScalarConsumeNewline_ok : qok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; qokw
instance scanBlockScalarBody_ok : qok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; qokw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : qok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; qokw
instance scanAnchorOrAlias_ok : qok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; qokw
instance scanVerbatimTag_ok : qok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; qokw
instance scanTag_ok : qok_type% scanTag := by
  intros; unfold scanTag; qokw
instance scanYamlDirective_ok : qok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; qokw
instance scanTagDirective_ok : qok_type% scanTagDirective := by
  intros; unfold scanTagDirective; qokw
instance scanDirective_ok : qok_type% scanDirective := by
  intros; unfold scanDirective; qokw
instance scanDocumentEnd_ok : qok_type% scanDocumentEnd := by
  intros; unfold scanDocumentEnd; qokw
instance scanBlockEntryValidate_ok : qok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; qokw
instance scanBlockEntry_ok : qok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; qokw
instance scanKeyValidate_ok : qok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; qokw
instance scanKey_ok : qok_type% scanKey := by
  intros; unfold scanKey; qokw
instance scanValueValidate_ok : qok_type% scanValueValidate := by
  intros; unfold scanValueValidate; qokw
instance scanValueIndentTabCheck_ok : qok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; qokw
instance scanValueTabCheck_ok : qok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; qokw
instance scanValue_ok : qok_type% scanValue := by
  intros; unfold scanValue; qokw
instance validateFlowClose_ok : qok_type% validateFlowClose := by
  intros; unfold validateFlowClose; qokw
instance scanFlowEntry_ok : qok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; qokw
instance scanNextToken_checkFlowAdjacency_ok : qok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; qokw
instance scanNextToken_preprocess_ok : qok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; qokw
instance scanNextToken_dispatchStructural_ok : qok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; qokw
instance scanNextToken_dispatchFlowIndicators_ok : qok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; qokw
instance scanNextToken_dispatchBlockIndicators_ok : qok_type% scanNextToken_dispatchBlockIndicators := by
  intros; unfold scanNextToken_dispatchBlockIndicators; qokw
instance validateAliasClose_ok : qok_type% validateAliasClose := by
  intros; unfold validateAliasClose; qokw
lemma nonquoteContent_ok (s : ScannerState) (c : Char) (hc : c ≠ '"') : Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent; qokw
  all_goals simp_all
instance scanNextToken_checkFlowValueIndent_ok : qok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; qokw
instance scanLoop_checkFlowValueIndent_ok : qok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; qokw
instance scanNextToken_checkNoPendingDirectives_ok : qok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; qokw
instance scanNextToken_checkBareDocument_ok : qok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; qokw
instance scanNextToken_checkDanglingNode_ok : qok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; qokw
instance scanLoop_checkDanglingNode_ok : qok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; qokw
instance scanNextToken_checkAdjacentValue_ok : qok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; qokw

/-- This exact native walk consumes one reading at a double-quote landing.
No other dispatch path can produce any of the four errors. -/
lemma step_ok (s : ScannerState)
    (hQ : ∀ p, scanNextToken_preprocess s = .ok (some (p, '"')) →
      Ok tc (scanNextToken_dispatchContent (adOf p) '"')) : Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => qokw
  | some p =>
    obtain ⟨s2,c⟩ := p
    have hcontent : Ok tc (scanNextToken_dispatchContent (adOf s2) c) := by
      by_cases hc : c = '"'
      · subst c; exact hQ s2 hr
      · exact nonquoteContent_ok _ _ hc
    change Ok tc _
    qokw
    all_goals first | exact hcontent | (simpa [adOf] using hcontent)

lemma four_not {b : Bool} {e : ScanError} (h : RaisedBut b e) :
    e.ctorIdx ≠ 3 ∧ e.ctorIdx ≠ 4 ∧ e.ctorIdx ≠ 5 ∧ e.ctorIdx ≠ 6 := by
  cases e <;> first | exact False.elim h | exact ⟨Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl⟩

lemma raised_of_four_not {b : Bool} {e : ScanError}
    (h : e.ctorIdx ≠ 3 ∧ e.ctorIdx ≠ 4 ∧ e.ctorIdx ≠ 5 ∧ e.ctorIdx ≠ 6) : RaisedBut b e := by
  cases e <;> first | exact True.intro | exact h.1 rfl | exact h.2.1 rfl | exact h.2.2.1 rfl | exact h.2.2.2 rfl

lemma four_end {s : ScannerState} {e : ScanError} (h : EndError s e) : RaisedBut false e := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,he⟩ | ⟨_,_,_,he⟩
  · exact True.intro
  · exact True.intro
  · exact (scanLoop_checkDanglingNode_ok (tc:=false) s).ok e he
  · exact (scanLoop_checkFlowValueIndent_ok (tc:=false) s).ok e he


#print axioms step_ok
#print axioms four_end
end L4YAML.Tests.Guards.QuoteEscapeNative
