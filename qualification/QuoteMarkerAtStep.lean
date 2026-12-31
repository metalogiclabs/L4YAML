import GrammarRenewalQuoteWindow
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.QuoteMarkerAtStep

/-- Marker errors occur only in the quoted scalar continuations. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .documentMarkerInScalar .. => False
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
elab "qmok_type% " f:ident : term => do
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
elab "qmok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "qmok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "qmok_have: no `have`"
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
macro "qmokw" : tactic => `(tactic| (
  repeat' first
    | qmok_have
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

instance skipToContentWs_ok : qmok_type% skipToContentWs := by
  intros; unfold skipToContentWs; qmokw
instance skipToContentLoop_ok : qmok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> qmokw
instance skipToContent_ok : qmok_type% skipToContent := by
  intros; unfold skipToContent; qmokw
instance foldQuotedNewlines_ok : qmok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; qmokw
instance validateTrailingContent_ok : qmok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; qmokw
instance collectPlainScalarLoop_ok : qmok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> qmokw
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> qmokw
instance scanPlainScalar_ok : qmok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; qmokw
instance scanBlockScalarConsumeNewline_ok : qmok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; qmokw
instance scanBlockScalarBody_ok : qmok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; qmokw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : qmok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; qmokw
instance scanAnchorOrAlias_ok : qmok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; qmokw
instance scanVerbatimTag_ok : qmok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; qmokw
instance scanTag_ok : qmok_type% scanTag := by
  intros; unfold scanTag; qmokw
instance scanYamlDirective_ok : qmok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; qmokw
instance scanTagDirective_ok : qmok_type% scanTagDirective := by
  intros; unfold scanTagDirective; qmokw
instance scanDirective_ok : qmok_type% scanDirective := by
  intros; unfold scanDirective; qmokw
instance scanDocumentEnd_ok : qmok_type% scanDocumentEnd := by
  intros; unfold scanDocumentEnd; qmokw
instance scanBlockEntryValidate_ok : qmok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; qmokw
instance scanBlockEntry_ok : qmok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; qmokw
instance scanKeyValidate_ok : qmok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; qmokw
instance scanKey_ok : qmok_type% scanKey := by
  intros; unfold scanKey; qmokw
instance scanValueValidate_ok : qmok_type% scanValueValidate := by
  intros; unfold scanValueValidate; qmokw
instance scanValueIndentTabCheck_ok : qmok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; qmokw
instance scanValueTabCheck_ok : qmok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; qmokw
instance scanValue_ok : qmok_type% scanValue := by
  intros; unfold scanValue; qmokw
instance validateFlowClose_ok : qmok_type% validateFlowClose := by
  intros; unfold validateFlowClose; qmokw
instance scanFlowEntry_ok : qmok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; qmokw
instance scanNextToken_checkFlowAdjacency_ok : qmok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; qmokw
instance scanNextToken_preprocess_ok : qmok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; qmokw
instance scanNextToken_dispatchStructural_ok : qmok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; qmokw
instance scanNextToken_dispatchFlowIndicators_ok : qmok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; qmokw
instance scanNextToken_dispatchBlockIndicators_ok : qmok_type% scanNextToken_dispatchBlockIndicators := by
  intros; unfold scanNextToken_dispatchBlockIndicators; qmokw
instance validateAliasClose_ok : qmok_type% validateAliasClose := by
  intros; unfold validateAliasClose; qmokw
lemma nonquoteContent_ok (s : ScannerState) (c : Char) (hc : c ≠ '"') (hs : c≠'\'') : Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent; qmokw
  all_goals simp_all
instance scanNextToken_checkFlowValueIndent_ok : qmok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; qmokw
instance scanLoop_checkFlowValueIndent_ok : qmok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; qmokw
instance scanNextToken_checkNoPendingDirectives_ok : qmok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; qmokw
instance scanNextToken_checkBareDocument_ok : qmok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; qmokw
instance scanNextToken_checkDanglingNode_ok : qmok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; qmokw
instance scanLoop_checkDanglingNode_ok : qmok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; qmokw
instance scanNextToken_checkAdjacentValue_ok : qmok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; qmokw

/-- Only native quote content dispatch can raise the marker error. -/
lemma step_ok (s : ScannerState)
    (hQ : ∀ p, scanNextToken_preprocess s = .ok (some (p, '"')) →
      Ok tc (scanNextToken_dispatchContent (adOf p) '"'))
    (hS : ∀ p, scanNextToken_preprocess s=.ok (some (p,'\'')) →
      Ok tc (scanNextToken_dispatchContent (adOf p) '\'')) : Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => qmokw
  | some p =>
    obtain ⟨s2,c⟩ := p
    have hcontent : Ok tc (scanNextToken_dispatchContent (adOf s2) c) := by
      by_cases hc : c = '"'
      · subst c; exact hQ s2 hr
      · by_cases hs : c='\''
        · subst c; exact hS s2 hr
        · exact nonquoteContent_ok _ _ hc hs
    change Ok tc _
    qmokw
    all_goals first | exact hcontent | (simpa [adOf] using hcontent)


lemma marker_end {s : ScannerState} {e : ScanError} (h : EndError s e) : RaisedBut false e := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,he⟩ | ⟨_,_,_,he⟩
  · exact True.intro
  · exact True.intro
  · exact (scanLoop_checkDanglingNode_ok (tc:=false) s).ok e he
  · exact (scanLoop_checkFlowValueIndent_ok (tc:=false) s).ok e he

open L4YAML.Tests.Guards.GrammarRenewalQuoteWindow
open L4YAML.Tests.Guards.QuotedMarkerWalk
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Proofs.CouplingBridge

theorem leaf14_universal : ScansAt 14 := by
  intro i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : RaisedBut false e := by
    rcases hsite with hx|⟨_,hend⟩
    · apply (step_ok (tc:=false) s (fun p hp => ?_) (fun p hp => ?_)).ok e hx
      · obtain ⟨q,z,hcorr,hquote,hfree⟩ := native_window hm path hp (.inl rfl)
        cases hquote with | double hquote =>
          have hpk : (adOf p).peek?=some '"' := by rw [adOf_peek]; exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hp
          refine ⟨fun er her => ?_⟩
          have hn := dq_dispatch (ad_corr hcorr) hpk hquote hfree her
          cases er <;> first | exact True.intro | exact (hn rfl).elim
      · obtain ⟨q,z,hcorr,hquote,hfree⟩ := native_window hm path hp (.inr rfl)
        cases hquote with | single hquote hn =>
          have hpk : (adOf p).peek?=some '\'' := by rw [adOf_peek]; exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hp
          refine ⟨fun er her => ?_⟩
          have hnot := sq_dispatch (ad_corr hcorr) hpk hquote hn hfree her
          cases er <;> first | exact True.intro | exact (hnot rfl).elim
    · exact marker_end hend
  have hn : e.ctorIdx≠14 := by cases e <;> first | exact hsafe.elim | exact Nat.ne_of_beq_eq_false rfl
  exact hn he

#print axioms leaf14_universal
end L4YAML.Tests.Guards.QuoteMarkerAtStep
