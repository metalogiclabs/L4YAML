import GrammarDirectiveSource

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

namespace L4YAML.Tests.Guards.PropertyLexicalAtStep
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.ScanKeyUp L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.GrammarRenewalProperty
open L4YAML.Tests.Guards.GrammarRenewalScalarHeader
open L4YAML.Tests.Guards.GrammarDirectiveSource
open L4YAML.Tests.Guards.GrammarBlockOwnerNative

/-- Not one of the six constructors the scanner's source does not raise, not `fuelExhausted`, not
    `sameLineExplicitValue`; and, at `b = false`, not `trailingContentAfterDocEnd`, which `scanDocumentEnd`
    alone raises (item 899: the walk is shared, a caller answers for that one site). -/
def RaisedBut (b : Bool) : ScanError → Prop
  | .expectedNewline .. | .directiveAfterContent .. | .emptyAnchorName .. | .emptyVerbatimTagURI .. | .unterminatedVerbatimTag .. | .unterminatedFlowCollection .. | .duplicateTagDirective .. | .expectedToken .. | .nestingDepthExceeded .. | .multipleDocuments ..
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
elab "prop_ok_type% " f:ident : term => do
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
elab "prop_ok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "prop_ok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "prop_ok_have: no `have`"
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
macro "prop_okw" : tactic => `(tactic| (
  repeat' first
    | prop_ok_have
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

instance skipToContentWs_ok : prop_ok_type% skipToContentWs := by
  intros; unfold skipToContentWs; prop_okw
instance skipToContentLoop_ok : prop_ok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> prop_okw
instance skipToContent_ok : prop_ok_type% skipToContent := by
  intros; unfold skipToContent; prop_okw
instance parseHexEscape_ok : prop_ok_type% parseHexEscape := by
  intros; unfold parseHexEscape; prop_okw
instance processEscape_ok : prop_ok_type% processEscape := by
  intros; unfold processEscape; prop_okw
instance foldQuotedNewlines_ok : prop_ok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; prop_okw
instance validateTrailingContent_ok : prop_ok_type% validateTrailingContent := by
  intros; unfold validateTrailingContent; prop_okw
instance collectDoubleQuotedLoop_ok : prop_ok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; prop_okw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; prop_okw
instance scanDoubleQuoted_ok : prop_ok_type% scanDoubleQuoted := by
  intros; unfold scanDoubleQuoted; prop_okw
instance collectSingleQuotedLoop_ok : prop_ok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> prop_okw
instance scanSingleQuoted_ok : prop_ok_type% scanSingleQuoted := by
  intros; unfold scanSingleQuoted; prop_okw
instance collectPlainScalarLoop_ok : prop_ok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> prop_okw
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> prop_okw
instance scanPlainScalar_ok : prop_ok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; prop_okw
instance scanBlockScalarBody_ok : prop_ok_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; prop_okw
  all_goals
    refine ok_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_raised (congrArg Prod.snd h)
lemma scanBlockScalar_ok (s : ScannerState)
    (h : ∃ t, scanBlockScalarConsumeNewline
      (scanBlockScalarSkipComment (skipWhitespace (parseBlockHeaderLoop s.advance .clip none 2).2.2))=.ok t) :
    Ok tc (scanBlockScalar s) := by
  obtain ⟨t,ht⟩ := h
  unfold scanBlockScalar
  simp only [ht]
  exact scanBlockScalarBody_ok _ _ _ _ _ _
instance scanYamlDirective_ok : prop_ok_type% scanYamlDirective := by
  intros; unfold scanYamlDirective; prop_okw
instance scanTagDirective_ok : prop_ok_type% scanTagDirective := by
  intros; unfold scanTagDirective; prop_okw
lemma scanDirective_ok (s : ScannerState) (ha : s.allowDirectives=true) : Ok tc (scanDirective s) := by
  unfold scanDirective
  simp only [ha,Bool.not_true,Bool.false_eq_true,if_false]
  prop_okw
/-- The one site of `trailingContentAfterDocEnd`: at `b = true` only. -/
instance scanDocumentEnd_ok (s : ScannerState) : Ok true (scanDocumentEnd s) := by
  intros; unfold scanDocumentEnd; prop_okw
instance scanBlockEntryValidate_ok : prop_ok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; prop_okw
instance scanBlockEntry_ok : prop_ok_type% scanBlockEntry := by
  intros; unfold scanBlockEntry; prop_okw
instance scanKeyValidate_ok : prop_ok_type% scanKeyValidate := by
  intros; unfold scanKeyValidate; prop_okw
instance scanKey_ok : prop_ok_type% scanKey := by
  intros; unfold scanKey; prop_okw
/-- `sameLineExplicitValue`'s guard, refuted by the caller (item 836): a pending `?` with no saved key,
    outside flow, is not on this line. -/
lemma scanValueValidate_ok (s : ScannerState)
    (hl : ∀ ek, s.explicitKeyLine = some ek → s.simpleKey.possible = false → s.inFlow = false →
      s.line ≠ ek) : Ok tc (scanValueValidate s) := by
  unfold scanValueValidate; prop_okw
  all_goals exact absurd (by simp_all) (hl _ ‹_› (by simp_all) (by simp_all))
instance scanValueIndentTabCheck_ok : prop_ok_type% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; prop_okw
instance scanValueTabCheck_ok : prop_ok_type% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; prop_okw
lemma scanValue_ok (s : ScannerState) (hS : Saved s) : Ok tc (scanValue s) := by
  have := scanValueValidate_ok (tc := tc) _ (clearKey_line hS)
  unfold scanValue; prop_okw
instance validateFlowClose_ok : prop_ok_type% validateFlowClose := by
  intros; unfold validateFlowClose; prop_okw
instance scanFlowEntry_ok : prop_ok_type% scanFlowEntry := by
  intros; unfold scanFlowEntry; prop_okw
instance scanNextToken_checkFlowAdjacency_ok : prop_ok_type% scanNextToken_checkFlowAdjacency := by
  intros; unfold scanNextToken_checkFlowAdjacency; prop_okw
instance scanNextToken_preprocess_ok : prop_ok_type% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; prop_okw
/-- The marker dispatch calls `scanDocumentEnd` at column 0 on a `...` only: its caller answers for that call. -/
lemma scanNextToken_dispatchStructural_ok (s : ScannerState) (c : Char)
    (hD : s.col = 0 → atDocumentEnd s = true → Ok tc (scanDocumentEnd s))
    (hA : c='%' → s.allowDirectives=true) :
    Ok tc (scanNextToken_dispatchStructural s c) := by
  unfold scanNextToken_dispatchStructural; prop_okw
  all_goals first | exact hD (by simp_all) (by simp_all) | exact scanDirective_ok _ (hA (by simp_all))
instance scanNextToken_dispatchFlowIndicators_ok : prop_ok_type% scanNextToken_dispatchFlowIndicators := by
  intros; unfold scanNextToken_dispatchFlowIndicators; prop_okw
lemma scanNextToken_dispatchBlockIndicators_ok (s : ScannerState) (c : Char) (hS : Saved s) :
    Ok tc (scanNextToken_dispatchBlockIndicators s c) := by
  have := scanValue_ok (tc := tc) s hS
  unfold scanNextToken_dispatchBlockIndicators; prop_okw
instance validateAliasClose_ok : prop_ok_type% validateAliasClose := by
  intros; unfold validateAliasClose; prop_okw
lemma scanNextToken_dispatchContent_ok (s : ScannerState) (c : Char)
    (hA : c='&' → ∃ t, scanAnchorOrAlias s true=.ok t)
    (hB : c='*' → ∃ t, scanAnchorOrAlias s false=.ok t)
    (hT : c='!' → ∃ t, scanTag s=.ok t)
    (hH : HeaderChar c → ∃ t, scanBlockScalarConsumeNewline
      (scanBlockScalarSkipComment (skipWhitespace (parseBlockHeaderLoop s.advance .clip none 2).2.2))=.ok t) : Ok tc (scanNextToken_dispatchContent s c) := by
  have success_ok : ∀ r : Except ScanError ScannerState, (∃ t, r=.ok t) → Ok tc r := by
    intro r hr; obtain ⟨t,rfl⟩ := hr; exact ok_ok _
  unfold scanNextToken_dispatchContent; prop_okw
  all_goals first
    | exact success_ok _ (hA (by simp_all))
    | exact success_ok _ (hB (by simp_all))
    | exact success_ok _ (hT (by simp_all))
    | exact scanBlockScalar_ok _ (hH (by simp_all [HeaderChar]))
instance scanNextToken_checkFlowValueIndent_ok : prop_ok_type% scanNextToken_checkFlowValueIndent := by
  intros; unfold scanNextToken_checkFlowValueIndent; prop_okw
instance scanLoop_checkFlowValueIndent_ok : prop_ok_type% scanLoop_checkFlowValueIndent := by
  intros; unfold scanLoop_checkFlowValueIndent; prop_okw
instance scanNextToken_checkNoPendingDirectives_ok : prop_ok_type% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; prop_okw
instance scanNextToken_checkBareDocument_ok : prop_ok_type% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; prop_okw
instance scanNextToken_checkDanglingNode_ok : prop_ok_type% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; prop_okw
instance scanLoop_checkDanglingNode_ok : prop_ok_type% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; prop_okw
instance scanNextToken_checkAdjacentValue_ok : prop_ok_type% scanNextToken_checkAdjacentValue := by
  intros; unfold scanNextToken_checkAdjacentValue; prop_okw
/-- One step from a `KeyUp` state: the `:` dispatch reads a `Saved` one. -/
lemma scanNextToken_ok (s : ScannerState) (hK : KeyUp s)
    (hD : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → p.col = 0 → atDocumentEnd p = true →
      Ok tc (scanDocumentEnd p))
    (hP : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
      (c='&' → ∃ t, scanAnchorOrAlias (adOf p) true=.ok t) ∧
      (c='*' → ∃ t, scanAnchorOrAlias (adOf p) false=.ok t) ∧
      (c='!' → ∃ t, scanTag (adOf p)=.ok t))
    (hH : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → HeaderChar c →
      ∃ t, scanBlockScalarConsumeNewline
        (scanBlockScalarSkipComment (skipWhitespace (parseBlockHeaderLoop (adOf p).advance .clip none 2).2.2))=.ok t)
    (hA : ∀ p, scanNextToken_preprocess s=.ok (some (p,'%')) → p.allowDirectives=true) :
    Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => prop_okw
  | some p =>
    obtain ⟨s2, c⟩ := p
    have := scanNextToken_dispatchBlockIndicators_ok (tc := tc) _ c (saved_dispatch hr hK).2
    have := scanNextToken_dispatchStructural_ok s2 c (hD s2 c hr) (fun he => hA s2 (he ▸ hr))
    obtain ⟨hA,hB,hT⟩ := hP s2 c hr
    have hcontent : Ok tc (scanNextToken_dispatchContent (adOf s2) c) :=
      scanNextToken_dispatchContent_ok _ _ hA hB hT (hH s2 c hr)
    prop_okw


lemma excluding_three {e : ScanError} (hr : RaisedBut true e) :
    e.ctorIdx≠7 ∧ e.ctorIdx≠12 ∧ e.ctorIdx≠44 ∧ e.ctorIdx≠45 ∧ e.ctorIdx≠46 := by
  cases e <;> first | exact False.elim hr | exact ⟨Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl,Nat.ne_of_beq_eq_false rfl⟩

theorem five_header_directive_property_leaves : ∀ k, k=7 ∨ k=12 ∨ (44≤k ∧ k≤46) → ScansAt k := by
  intro k hk i e hs he hm
  obtain ⟨s,path,h⟩ := refusal_local hs
  have hR : RaisedBut true e := by
    rcases h with h|⟨h,hend⟩
    · have hP : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
          (c='&' → ∃ t, scanAnchorOrAlias (adOf p) true=.ok t) ∧
          (c='*' → ∃ t, scanAnchorOrAlias (adOf p) false=.ok t) ∧
          (c='!' → ∃ t, scanTag (adOf p)=.ok t) := by
        intro p c hp
        by_cases hc : PropertyHead c
        · exact native_property_reads hm path hp hc
        · exact ⟨fun h => (hc (.inl h)).elim,fun h => (hc (.inr (.inl h))).elim,fun h => (hc (.inr (.inr h))).elim⟩
      exact (scanNextToken_ok (tc:=true) s (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).2
        (fun _ _ _ _ _ => inferInstance) hP (fun _ _ hp hc => native_header_consumes hm path hp hc) (fun _ hp => native_directive_allowed hm path hp)).ok e h
    · rcases hend with ⟨hf,rfl⟩|⟨_,_,rfl⟩|⟨_,_,hh⟩|⟨_,_,_,hh⟩
      · exact False.elim (by
          have hz := L4YAML.Tests.Guards.GrammarRenewalStreamRun.stream_eof hm path h
          omega)
      · exact True.intro
      · exact (scanLoop_checkDanglingNode_ok (tc:=true) s).ok e hh
      · exact (scanLoop_checkFlowValueIndent_ok (tc:=true) s).ok e hh
  obtain ⟨h7,h12,h44,h45,h46⟩ := excluding_three hR
  omega

theorem three_property_leaves : ∀ k, 44≤k → k≤46 → ScansAt k :=
  fun k hlo hhi => five_header_directive_property_leaves k (.inr (.inr ⟨hlo,hhi⟩))

theorem leaf7_universal : ScansAt 7 := five_header_directive_property_leaves 7 (.inl rfl)
theorem leaf12_universal : ScansAt 12 := five_header_directive_property_leaves 12 (.inr (.inl rfl))
theorem leaf44_universal : ScansAt 44 := three_property_leaves 44 (by decide) (by decide)
theorem leaf45_universal : ScansAt 45 := three_property_leaves 45 (by decide) (by decide)
theorem leaf46_universal : ScansAt 46 := three_property_leaves 46 (by decide) (by decide)

#print axioms five_header_directive_property_leaves
#print axioms leaf12_universal
#print axioms leaf7_universal
#print axioms three_property_leaves
#print axioms scanNextToken_ok
end L4YAML.Tests.Guards.PropertyLexicalAtStep
