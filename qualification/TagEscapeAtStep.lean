import GrammarRenewalProperty
import GrammarTagLexical
import Tests.Guards.Proofs.DirectiveLine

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

namespace L4YAML.Tests.Guards.TagEscapeAtStep
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.ScanKeyUp L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.GrammarRenewalProperty L4YAML.Tests.Guards.GrammarTagLexical
open L4YAML.Tests.Guards.GrammarLicensedDispatch

/-- Not one of the six constructors the scanner's source does not raise, not `fuelExhausted`, not
    `sameLineExplicitValue`; and, at `b = false`, not `trailingContentAfterDocEnd`, which `scanDocumentEnd`
    alone raises (item 899: the walk is shared, a caller answers for that one site). -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .malformedUriEscape .. => False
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
elab "tag_ok_type% " f:ident : term => do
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

lemma propErr_raised (c : Char) (s : ScannerState) (r : Except ScanError ScannerState)
    (he : propertyScanEscapesOk r=true) : RaisedBut tc (propertyScanErr c s r) := by
  simp [propertyScanErr,he,RaisedBut]

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "tag_ok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "tag_ok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "tag_ok_have: no `have`"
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
macro "tag_okw" : tactic => `(tactic| (
  repeat' first
    | tag_ok_have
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

instance skipToContentWs_ok : tag_ok_type% skipToContentWs := by
  intros; unfold skipToContentWs; tag_okw
instance skipToContentLoop_ok : tag_ok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> tag_okw
instance skipToContent_ok : tag_ok_type% skipToContent := by
  intros; unfold skipToContent; tag_okw
instance parseHexEscape_ok : tag_ok_type% parseHexEscape := by
  intros; unfold parseHexEscape; tag_okw
instance processEscape_ok : tag_ok_type% processEscape := by
  intros; unfold processEscape; tag_okw
instance foldQuotedNewlines_ok : tag_ok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; tag_okw
instance validateTrailingContent_ok : tag_ok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; tag_okw
instance collectDoubleQuotedLoop_ok : tag_ok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; tag_okw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; tag_okw
instance scanDoubleQuoted_ok : tag_ok_type% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; tag_okw
instance collectSingleQuotedLoop_ok : tag_ok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> tag_okw
instance scanSingleQuoted_ok : tag_ok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; tag_okw
instance collectPlainScalarLoop_ok : tag_ok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> tag_okw
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> tag_okw
instance scanPlainScalar_ok : tag_ok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; tag_okw
instance scanBlockScalarConsumeNewline_ok : tag_ok_type% scanBlockScalarConsumeNewline := by
  intros; unfold scanBlockScalarConsumeNewline; tag_okw
instance scanBlockScalarBody_ok : tag_ok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; tag_okw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
instance scanBlockScalar_ok : tag_ok_type% scanBlockScalar := by
  intros; unfold scanBlockScalar; tag_okw
instance scanAnchorOrAlias_ok : tag_ok_type% scanAnchorOrAlias := by
  intros; unfold scanAnchorOrAlias; tag_okw
instance scanVerbatimTag_ok : tag_ok_type% scanVerbatimTag := by
  intros; unfold scanVerbatimTag; tag_okw
instance scanTag_ok : tag_ok_type% scanTag := by
  intros; unfold scanTag; tag_okw
instance scanYamlDirective_ok : tag_ok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; tag_okw
/-- The one site of `trailingContentAfterDocEnd`: at `b = true` only. -/
instance scanDocumentEnd_ok (s : ScannerState) : Ok true (scanDocumentEnd s) := by
  intros; unfold scanDocumentEnd; tag_okw
instance scanBlockEntryValidate_ok : tag_ok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; tag_okw
instance scanBlockEntry_ok : tag_ok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; tag_okw
instance scanKeyValidate_ok : tag_ok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; tag_okw
instance scanKey_ok : tag_ok_type% scanKey := by
  intros; unfold scanKey; tag_okw
/-- `sameLineExplicitValue`'s guard, refuted by the caller (item 836): a pending `?` with no saved key,
    outside flow, is not on this line. -/
lemma scanValueValidate_ok (s : ScannerState)
    (hl : ∀ ek, s.explicitKeyLine = some ek → s.simpleKey.possible = false → s.inFlow = false →
      s.line ≠ ek) : Ok tc (scanValueValidate s) := by
  unfold scanValueValidate; tag_okw
  all_goals exact absurd (by simp_all) (hl _ ‹_› (by simp_all) (by simp_all))
instance scanValueIndentTabCheck_ok : tag_ok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; tag_okw
instance scanValueTabCheck_ok : tag_ok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; tag_okw
lemma scanValue_ok (s : ScannerState) (hS : Saved s) : Ok tc (scanValue s) := by
  have := scanValueValidate_ok (tc := tc) _ (clearKey_line hS)
  unfold scanValue; tag_okw
instance validateFlowClose_ok : tag_ok_type% validateFlowClose := by
  intros; unfold validateFlowClose; tag_okw
instance scanFlowEntry_ok : tag_ok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; tag_okw
instance scanNextToken_checkFlowAdjacency_ok : tag_ok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; tag_okw
instance scanNextToken_preprocess_ok : tag_ok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; tag_okw
/-- The marker dispatch calls `scanDocumentEnd` at column 0 on a `...` only: its caller answers for that call. -/
instance scanNextToken_dispatchFlowIndicators_ok : tag_ok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; tag_okw
lemma scanNextToken_dispatchBlockIndicators_ok (s : ScannerState) (c : Char) (hS : Saved s) :
    Ok tc (scanNextToken_dispatchBlockIndicators s c) := by
  have := scanValue_ok (tc := tc) s hS
  unfold scanNextToken_dispatchBlockIndicators; tag_okw
instance validateAliasClose_ok : tag_ok_type% validateAliasClose := by
  intros; unfold validateAliasClose; tag_okw
lemma scanNextToken_dispatchContent_ok (s : ScannerState) (c : Char)
    (he : c='!' → propertyScanEscapesOk (scanTag s)=true) : Ok tc (scanNextToken_dispatchContent s c) := by
  unfold scanNextToken_dispatchContent; tag_okw
  all_goals
    first | exact ok_err (propErr_raised _ _ _ (he (by simp_all))) | exact propErr_raised _ _ _ (he (by simp_all))
instance scanNextToken_checkFlowValueIndent_ok : tag_ok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; tag_okw
instance scanLoop_checkFlowValueIndent_ok : tag_ok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; tag_okw
instance scanNextToken_checkNoPendingDirectives_ok : tag_ok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; tag_okw
instance scanNextToken_checkBareDocument_ok : tag_ok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; tag_okw
instance scanNextToken_checkDanglingNode_ok : tag_ok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; tag_okw
instance scanLoop_checkDanglingNode_ok : tag_ok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; tag_okw
instance scanNextToken_checkAdjacentValue_ok : tag_ok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; tag_okw
/-- One step from a `KeyUp` state: the `:` dispatch reads a `Saved` one. -/
lemma scanNextToken_ok (s : ScannerState) (hK : KeyUp s)
    (hD : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
      Ok tc (scanNextToken_dispatchStructural p c))
    (hT : ∀ p, scanNextToken_preprocess s=.ok (some (p,'!')) →
      propertyScanEscapesOk (scanTag (adOf p))=true) : Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => tag_okw
  | some p =>
    obtain ⟨s2, c⟩ := p
    have := scanNextToken_dispatchBlockIndicators_ok (tc := tc) _ c (saved_dispatch hr hK).2
    have := hD s2 c hr
    have hcontent : Ok tc (scanNextToken_dispatchContent (adOf s2) c) :=
      scanNextToken_dispatchContent_ok _ _ (fun he => hT s2 (he ▸ hr))
    tag_okw


lemma raised_of_no38 {b : Bool} {e : ScanError} (h : e.ctorIdx≠38) : RaisedBut b e := by
  cases e <;> first | exact True.intro | exact h rfl
lemma raised_no38 {b : Bool} {e : ScanError} (h : RaisedBut b e) : e.ctorIdx≠38 := by
  cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl

theorem leaf38_universal : ScansAt 38 := by
  intro i e hs he hm
  obtain ⟨s,path,h⟩ := refusal_local hs
  have hR : RaisedBut true e := by
    rcases h with h|⟨_,hend⟩
    · have hD : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
          Ok true (scanNextToken_dispatchStructural p c) := by
        intro p c hp; exact ⟨fun er her => raised_of_no38 (L4YAML.Tests.Guards.DirectiveLine.structural_38 hm.1 path hp her)⟩
      have hT : ∀ p, scanNextToken_preprocess s=.ok (some (p,'!')) →
          propertyScanEscapesOk (scanTag (adOf p))=true := by
        intro p hp
        obtain ⟨q,r,hcorr,hlex⟩ := native_property_at_member hm path hp (.inr (.inr rfl))
        cases hlex with | tag h hs => exact original_tag_escapes (ad_corr hcorr) h hs
      exact (scanNextToken_ok (tc:=true) s (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).2 hD hT).ok e h
    · rcases hend with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,hh⟩|⟨_,_,_,hh⟩
      · exact True.intro
      · exact True.intro
      · exact (scanLoop_checkDanglingNode_ok (tc:=true) s).ok e hh
      · exact (scanLoop_checkFlowValueIndent_ok (tc:=true) s).ok e hh
  exact raised_no38 hR he

#print axioms leaf38_universal
#print axioms scanNextToken_ok
end L4YAML.Tests.Guards.TagEscapeAtStep
