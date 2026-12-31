import GrammarRenewalSingleQuote
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.QuoteLexicalAtStep

-- Reuses the structural proof-walk pattern in Tests.Guards.Proofs.ScanRaised,
-- specializing the safety predicate to the four escape error constructors.
/-- Escape refusal constructors 3–6 occur only in the double-quoted path. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .unterminatedScalar .. | .invalidControlChar .. | .unterminatedEscape .. | .unknownEscape .. | .invalidHexEscape .. | .unicodeOutOfRange .. => False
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
elab "sqok_type% " f:ident : term => do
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
elab "sqok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "sqok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "sqok_have: no `have`"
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
macro "sqokw" : tactic => `(tactic| (
  repeat' first
    | sqok_have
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

instance skipToContentWs_ok : sqok_type% skipToContentWs := by
  intros; unfold skipToContentWs; sqokw
instance skipToContentLoop_ok : sqok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> sqokw
instance skipToContent_ok : sqok_type% skipToContent := by
  intros; unfold skipToContent; sqokw
instance foldQuotedNewlines_ok : sqok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; sqokw
instance validateTrailingContent_ok : sqok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; sqokw
instance collectPlainScalarLoop_ok : sqok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> sqokw
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> sqokw
instance scanPlainScalar_ok : sqok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; sqokw
instance scanBlockScalarConsumeNewline_ok : sqok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; sqokw
instance scanBlockScalarBody_ok : sqok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; sqokw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : sqok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; sqokw
instance scanAnchorOrAlias_ok : sqok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; sqokw
instance scanVerbatimTag_ok : sqok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; sqokw
instance scanTag_ok : sqok_type% scanTag := by
  intros; unfold scanTag; sqokw
instance scanYamlDirective_ok : sqok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; sqokw
instance scanTagDirective_ok : sqok_type% scanTagDirective := by
  intros; unfold scanTagDirective; sqokw
instance scanDirective_ok : sqok_type% scanDirective := by
  intros; unfold scanDirective; sqokw
instance scanDocumentEnd_ok : sqok_type% scanDocumentEnd := by
  intros; unfold scanDocumentEnd; sqokw
instance scanBlockEntryValidate_ok : sqok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; sqokw
instance scanBlockEntry_ok : sqok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; sqokw
instance scanKeyValidate_ok : sqok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; sqokw
instance scanKey_ok : sqok_type% scanKey := by
  intros; unfold scanKey; sqokw
instance scanValueValidate_ok : sqok_type% scanValueValidate := by
  intros; unfold scanValueValidate; sqokw
instance scanValueIndentTabCheck_ok : sqok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; sqokw
instance scanValueTabCheck_ok : sqok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; sqokw
instance scanValue_ok : sqok_type% scanValue := by
  intros; unfold scanValue; sqokw
instance validateFlowClose_ok : sqok_type% validateFlowClose := by
  intros; unfold validateFlowClose; sqokw
instance scanFlowEntry_ok : sqok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; sqokw
instance scanNextToken_checkFlowAdjacency_ok : sqok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; sqokw
instance scanNextToken_preprocess_ok : sqok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; sqokw
instance scanNextToken_dispatchStructural_ok : sqok_type% scanNextToken_dispatchStructural := by
  intros; unfold scanNextToken_dispatchStructural; sqokw
instance scanNextToken_dispatchFlowIndicators_ok : sqok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; sqokw
instance scanNextToken_dispatchBlockIndicators_ok : sqok_type% scanNextToken_dispatchBlockIndicators := by
  intros; unfold scanNextToken_dispatchBlockIndicators; sqokw
instance validateAliasClose_ok : sqok_type% validateAliasClose := by
  intros; unfold validateAliasClose; sqokw
lemma nonquoteContent_ok (s : ScannerState) (c : Char) (hc : c ≠ '"') (hs : c≠'\'') : Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent; sqokw
  all_goals simp_all
instance scanNextToken_checkFlowValueIndent_ok : sqok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; sqokw
instance scanLoop_checkFlowValueIndent_ok : sqok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; sqokw
instance scanNextToken_checkNoPendingDirectives_ok : sqok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; sqokw
instance scanNextToken_checkBareDocument_ok : sqok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; sqokw
instance scanNextToken_checkDanglingNode_ok : sqok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; sqokw
instance scanLoop_checkDanglingNode_ok : sqok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; sqokw
instance scanNextToken_checkAdjacentValue_ok : sqok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; sqokw

/-- This exact native walk consumes one reading at a double-quote landing.
No other dispatch path can produce any of the four errors. -/
lemma step_ok (s : ScannerState)
    (hQ : ∀ p, scanNextToken_preprocess s = .ok (some (p, '"')) →
      Ok tc (scanNextToken_dispatchContent (adOf p) '"'))
    (hS : ∀ p, scanNextToken_preprocess s=.ok (some (p,'\'')) →
      Ok tc (scanNextToken_dispatchContent (adOf p) '\'')) : Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => sqokw
  | some p =>
    obtain ⟨s2,c⟩ := p
    have hcontent : Ok tc (scanNextToken_dispatchContent (adOf s2) c) := by
      by_cases hc : c = '"'
      · subst c; exact hQ s2 hr
      · by_cases hs : c='\''
        · subst c; exact hS s2 hr
        · exact nonquoteContent_ok _ _ hc hs
    change Ok tc _
    sqokw
    all_goals first | exact hcontent | (simpa [adOf] using hcontent)


lemma six_not {b : Bool} {e : ScanError} (h : RaisedBut b e) :
    e.ctorIdx≠2 ∧ e.ctorIdx≠3 ∧ e.ctorIdx≠4 ∧ e.ctorIdx≠5 ∧ e.ctorIdx≠6 ∧ e.ctorIdx≠23 := by
  cases e <;> first | exact False.elim h | exact ⟨Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl⟩

lemma raised_of_six_not {b : Bool} {e : ScanError}
    (h : e.ctorIdx≠2 ∧ e.ctorIdx≠3 ∧ e.ctorIdx≠4 ∧ e.ctorIdx≠5 ∧ e.ctorIdx≠6 ∧ e.ctorIdx≠23) : RaisedBut b e := by
  cases e <;> first | exact True.intro | exact h.1 rfl | exact h.2.1 rfl | exact h.2.2.1 rfl |
    exact h.2.2.2.1 rfl | exact h.2.2.2.2.1 rfl | exact h.2.2.2.2.2 rfl

lemma six_end {s : ScannerState} {e : ScanError} (h : EndError s e) : RaisedBut false e := by
  rcases h with ⟨_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,he⟩ | ⟨_,_,_,he⟩
  · exact True.intro
  · exact True.intro
  · exact (scanLoop_checkDanglingNode_ok (tc:=false) s).ok e he
  · exact (scanLoop_checkFlowValueIndent_ok (tc:=false) s).ok e he

open L4YAML.Tests.Guards.GrammarRenewalQuote
open L4YAML.Tests.Guards.GrammarRenewalSingleQuote
open L4YAML.Tests.Guards.GrammarQuotedSiteSafety
open L4YAML.Tests.Guards.SingleQuotedLexicalWalk
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.IffGapCensus
theorem six_quote_leaves : ∀ k, (2≤k ∧ k≤6) ∨ k=23 → ScansAt k := by
  intro k hk i e hs he hm
  obtain ⟨s,path,hsite⟩ := refusal_local hs
  have hsafe : RaisedBut false e := by
    rcases hsite with hx|⟨_,hend⟩
    · apply (step_ok (tc:=false) s (fun p hp => ?_) (fun p hp => ?_)).ok e hx
      · obtain ⟨q,hcorr,n,ctx,r,hquote⟩ := native_double_at_member hm path hp
        have hpk : (adOf p).peek?=some '"' := by rw [adOf_peek]; exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hp
        exact ⟨fun er her => raised_of_six_not (six_sites (ad_corr hcorr) hpk hquote her)⟩
      · obtain ⟨q,hcorr,n,ctx,r,hquote,hn⟩ := native_single_at_member hm path hp
        have hpk : (adOf p).peek?=some '\'' := by rw [adOf_peek]; exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hp
        refine ⟨fun er her => ?_⟩
        obtain ⟨h2,h23⟩ := single_two_sites (ad_corr hcorr) hpk hquote hn her
        obtain ⟨h3,h4,h5,h6⟩ := L4YAML.Tests.Guards.QuoteEscapeNative.four_not
          ((L4YAML.Tests.Guards.QuoteEscapeNative.nonquoteContent_ok (tc:=false) (adOf p) '\'' (by decide)).ok er her)
        exact raised_of_six_not ⟨h2,h3,h4,h5,h6,h23⟩
    · exact six_end hend
  obtain ⟨h2,h3,h4,h5,h6,h23⟩ := six_not hsafe
  omega

theorem leaf2_universal : ScansAt 2 := six_quote_leaves 2 (by decide)
theorem leaf23_universal : ScansAt 23 := six_quote_leaves 23 (by decide)

#print axioms six_quote_leaves
#print axioms leaf2_universal
#print axioms leaf23_universal
end L4YAML.Tests.Guards.QuoteLexicalAtStep
