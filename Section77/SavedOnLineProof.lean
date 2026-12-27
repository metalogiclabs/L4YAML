import InheritedRunComplete
/- Adapted proof sections from nasa-jpl/L4YAML at 0c26f5809751dad35200f53d751e3dbaeed21c95.
The executable row searches import the entire emitter. Only the proof sections
are dependencies of the scanner trace. Source ranges below are inclusive. -/
-- The strict scanner requires CanStep, supplied by the existing opening step.
-- Its directive additionally stops on forbidden characters.
-- TraceSidePrice.lean 23,25;390,506
namespace Tests.AdversarialInstantiation.P957
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
/-! ## The skeleton for `closeKeyRest` (compiles; route compiles, not a payment)

`SideCloseKeyRest` off three named OPEN facts.  Nothing here is a payer: `TraceSidesCensus` reads
none of it. -/

/-- A landing a base open owed the key's state at: `KeyOpenPathOn.opened`'s premises, the open's
own step among them. -/
def Owed (input : String) (p : ScannerState) : Prop :=
  ∃ sc0 c, ScanPrefix input sc0 ∧ sc0.flowLevel = 0 ∧
    scanNextToken_preprocess sc0 = .ok (some (p, c)) ∧ KeyOpenOwed input sc0 p ∧
    ∃ s1, scanNextToken sc0 = .ok (some s1) ∧ 1 ≤ s1.flowLevel

/-- The path keeps what its open owed (`KeyOpenPathOn.base` drops it). -/
lemma owed_of_path {P : ScannerState → Prop} {input : String} {sc : ScannerState}
    (h : KeyOpenPathOn P input sc) : KeyOpenPathOn (fun p => P p ∧ Owed input p) input sc := by
  induction h with
  | opened path h_ok h0 h1 hp hr hP => exact .opened path h_ok h0 h1 hp hr ⟨hP, _, _, path, h0, hp, hr, _, h_ok, h1⟩
  | step _ h_ok h1 h1' ih => exact ih.step h_ok h1 h1'

/-- The measured part of `CloseLine`: the close restores the owed open's key, value line and levels. -/
lemma close_owed {P : ScannerState → Prop} {input : String} {sc s' : ScannerState}
    (C : CloseStep input sc s') (hk : KeyOpenPathOn P input sc) :
    ∃ p, Owed input p ∧ P p ∧ s'.simpleKey = p.simpleKey ∧
      s'.implicitValueLine = p.implicitValueLine ∧ s'.indents = p.indents := by
  obtain ⟨_, p, _, _, _, ⟨hP, hO⟩, he, hiv, hin⟩ := (owed_of_path hk).close C.1 C.2.2.1
  exact ⟨p, hO, hP, he, hiv, hin⟩

/-- OPEN.  `close_owed`, the open's landing is not on a later line than the close, and the close reads
the `---` line the landing read (item 960's restatement: `contentOnDocumentStartLine` reads it). -/
def CloseLine (input : String) : Prop :=
  ∀ (P : ScannerState → Prop) sc s', CloseStep input sc s' → KeyOpenPathOn P input sc →
    ∃ p, Owed input p ∧ P p ∧ s'.simpleKey = p.simpleKey ∧
      s'.implicitValueLine = p.implicitValueLine ∧ s'.indents = p.indents ∧ p.line ≤ s'.line ∧
      s'.docStartLine = p.docStartLine

/-- The scanner refuses the `:` that would read the key a close restored, at the opens on `P`. -/
def RefusedOn (P : ScannerState → Prop) (input : String) : Prop :=
  ∀ p s' q s'', Owed input p → P p → ScanPrefix input s' → s'.flowLevel = 0 →
    s'.simpleKey = p.simpleKey → s'.implicitValueLine = p.implicitValueLine → s'.indents = p.indents →
    p.line ≤ s'.line → s'.docStartLine = p.docStartLine →
    scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
    q.simpleKey = s'.simpleKey → q.simpleKey.possible = true → q.simpleKey.pos.line = q.line →
    KeyKept q → False

/-- OPEN.  The open saved its own key, off an implicit value's line and off a sequence level's column
(`--- [a]: b`, `⇥[a]: b`). -/
def SavedOff (input : String) : Prop :=
  RefusedOn (fun p => p.simpleKeyAllowed = true ∧ ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input

/-- OPEN.  The open saved no key and stands on no implicit value's line (`- &x b: &y⏎  !u [c]: d`). -/
def UnsavedOff (input : String) : Prop :=
  RefusedOn (fun p => p.simpleKeyAllowed = false ∧ p.implicitValueLine ≠ some p.line) input

/-- Route compiles, not a payment.  On an implicit value's line the restored key is on the open's
line, so is the `:`, and the scanner refuses a second block `:` there (`a: &x [b]: c`; item 803's
argument without the key saved at the open). -/
lemma refused_valueLine (input : String) :
    RefusedOn (fun p => p.implicitValueLine = some p.line) input := by
  intro p s' q s'' ⟨sc0, c, path0, h00, hp0, _⟩ hv _ h0' he hiv _ hline _ hq hi hqk hposs h_cl h_kk
  have h_nfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, h0']; rfl
  have h_kp : p.simpleKey.pos.line ≤ p.line := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp0 with h | h
    · rw [h.2]; exact Nat.le_refl _
    · have hb := (bundle_of_prefix path0).cf.key (by rw [← h, ← he, ← hqk]; exact hposs)
      unfold L4YAML.Proofs.ColFloor.Behind at hb
      have := preprocess_line_ge hp0
      rw [h]; omega
  have h_ql := preprocess_line_ge hq
  rw [hqk, he] at h_cl
  have h1 : q.implicitValueLine = some q.line := by
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hq, hiv, hv]
    congr 1; omega
  have hmain : ∀ sd : ScannerState, sd.implicitValueLine = q.implicitValueLine → sd.line = q.line →
      sd.inFlow = false → scanNextToken_dispatchBlockIndicators sd ':' = .ok (some s'') → False := by
    intro sd h_i h_l h_f hdd
    have := (L4YAML.Proofs.StreamAccum.scanValue_ok_sameLine_false
      (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hdd) h_f).1
    rw [h_i, h_l, h1] at this
    simp at this
  exact hmain _ (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at h_nfq ⊢; split <;> exact h_nfq) hi.2

/-- **The skeleton**: `SideCloseKeyRest` off `CloseLine`, `SavedOff` and `UnsavedOff`.  A reduction;
none of the three is proved. -/
lemma sides_of_goals {input : String} (L : CloseLine input) (S : SavedOff input)
    (U : UnsavedOff input) : SideCloseKeyRest input := by
  intro sc s' C hk
  obtain ⟨p, hO, ⟨hnv, hns⟩, he, hiv, hind, hline, hdoc⟩ := L _ sc s' C hk
  have path' : ScanPrefix input s' := C.2.2.2.1.step C.1
  refine .inr fun q s'' hq hi => ?_
  have h_nfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, C.2.2.1]; rfl
  rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hq with h | h
  · exact .inr (.inr (.inl (by rw [h.2]; rfl)))
  by_cases hposs : q.simpleKey.possible = false
  · exact .inr (.inr (.inr (.inl hposs)))
  replace hposs : q.simpleKey.possible = true := by simpa using hposs
  by_cases h_beh : q.simpleKey.pos.offset = q.offset
  · exact .inr (.inr (.inl h_beh))
  by_cases h_ek : ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l
  · exact .inr (.inr (.inr (.inr h_ek)))
  exfalso
  have h_kk : KeyKept q := fun l hl =>
    Classical.byContradiction fun hn => h_ek ⟨l, hl, fun h => hn (.inl h),
      Classical.byContradiction fun h => hn (.inr ⟨h_beh, h⟩)⟩
  have h_cl := colon_key_line hi h_nfq hposs h_kk
  by_cases ha : p.simpleKeyAllowed = true
  · exact S p s' q s'' hO ⟨ha, hnv, hns⟩ path' C.2.2.1 he hiv hind hline hdoc hq hi h hposs h_cl h_kk
  · replace ha : p.simpleKeyAllowed = false := by simpa using ha
    by_cases hv : p.implicitValueLine = some p.line
    · exact refused_valueLine input p s' q s'' hO hv path' C.2.2.1 he hiv hind hline hdoc hq hi h hposs h_cl h_kk
    · exact U p s' q s'' hO ⟨ha, hv⟩ path' C.2.2.1 he hiv hind hline hdoc hq hi h hposs h_cl h_kk

end Tests.AdversarialInstantiation.P957
-- CloseKeyLineRows.lean 17,19;201,421
namespace Tests.AdversarialInstantiation.P960
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open P957

/-! ## `CloseLine`, proved in the test tree (no library line; `TraceSidesCensus` reads none of it) -/

/-- The base open is a flow-indicator dispatch off its landing. -/
lemma open_flow {sc s' p : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (p, c))) :
    scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some s') := by
  obtain ⟨p', c', hp, hk⟩ := step_kind h_ok
  obtain ⟨rfl, rfl⟩ : p' = p ∧ c' = c := by
    have h := hp.symm.trans h_pre
    simpa using h
  have hfl : p'.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
  have hfa : (adOf p').flowLevel = sc.flowLevel := by rw [adOf_flowLevel, hfl]
  rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have := L4YAML.Proofs.ScannerCorrectness.scanDirective_preserves_flowLevel _ _ hd; omega
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · have := L4YAML.Proofs.ScannerCorrectness.scanDocumentStart_preserves_flowLevel p'; omega
    · have := L4YAML.Proofs.ScannerCorrectness.scanDocumentEnd_preserves_flowLevel _ _ hm; omega
  · exact hf
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
    unfold adOf at hfa; omega
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    unfold adOf at hfa; omega

/-- The base open's result stands on no earlier line than its landing. -/
lemma open_line {input : String} {sc s' p : ScannerState} {c : Char} (path : ScanPrefix input sc)
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (p, c))) : p.line ≤ s'.line := by
  obtain ⟨a, ha⟩ := corr_of_prefix path
  obtain ⟨b, hb⟩ := corr_of_prefix (path.step h_ok)
  obtain ⟨a', hp'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc a ha p c h_pre
  refine line_le_of_corr hp' hb
    ((scanNextToken_input ha h_ok).trans (L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre).symm) ?_
  have h_hm := L4YAML.Proofs.ScannerCorrectness.preprocess_hasMore sc p c h_pre
  have := L4YAML.Proofs.ScannerCorrectness.dispatchFlowIndicators_offset_gt (adOf p) s' c
    (by unfold adOf; split <;> exact h_hm) (open_flow h_ok h0 h1 h_pre)
  have e : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
  omega

/-- `,` keeps the `---` line. -/
lemma flowEntry_doc {s s' : ScannerState} (h : scanFlowEntry s = .ok s') : s'.docStartLine = s.docStartLine := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [L4YAML.Proofs.ScannerCorrectness.advance_preserves_docStartLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine]

/-- The flow-indicator dispatch keeps the `---` line. -/
lemma flowInd_doc {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) : s'.docStartLine = s.docStartLine := by
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (try (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h))
  all_goals first
    | rfl
    | (simp [scanFlowSequenceStart, scanFlowSequenceEnd, scanFlowMappingStart, scanFlowMappingEnd,
        L4YAML.Proofs.ScannerCorrectness.advance_preserves_docStartLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine]; done)
    | exact flowEntry_doc (by assumption)
    | simp_all

/-- A flow `?` keeps the `---` line. -/
lemma key_doc {s s' : ScannerState} (hf : s.inFlow = true) (h : scanKey s = .ok s') :
    s'.docStartLine = s.docStartLine := by
  unfold scanKey at h
  simp only [bind, Except.bind, hf, Bool.not_true, ite_eq_right Bool.false_ne_true] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [L4YAML.Proofs.ScannerCorrectness.advance_preserves_docStartLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine]

lemma prepare_doc (s : ScannerState) : (scanValuePrepare s).docStartLine = s.docStartLine := by
  unfold scanValuePrepare
  repeat' split
  all_goals first | rfl | (simp [L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine]; done) | (simp [pushMappingIndent]; split <;> simp [L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine])

/-- `:` keeps the `---` line. -/
lemma value_doc {s s' : ScannerState} (h : scanValue s = .ok s') : s'.docStartLine = s.docStartLine := by
  have key : (((scanValuePrepare (scanValueClearKey s)).emit YamlToken.value).advance).docStartLine
      = s.docStartLine := by
    rw [L4YAML.Proofs.ScannerCorrectness.advance_preserves_docStartLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine, prepare_doc]
    exact (L4YAML.Proofs.StreamAccum.scanValueClearKey_sameLine_reads s).2.2.2.2
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq] at h; subst h; exact key)

/-- The block-indicator dispatch inside a flow collection keeps the `---` line. -/
lemma blockInd_doc {s s' : ScannerState} {c : Char} (hf : s.inFlow = true)
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) : s'.docStartLine = s.docStartLine := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq, Option.some.injEq] at h
       subst h
       first
         | exact key_doc hf (by assumption)
         | exact value_doc (by assumption))
    | simp_all

/-- **A step inside a flow collection keeps the `---` line** (item 960's restatement): `docStartLine` has
one writer, `scanDocumentStart`, and no marker step succeeds there.  On the test tree: its callers are. -/
lemma flow_doc {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (h_ad : sc.allowDirectives = false) : s'.docStartLine = sc.docStartLine := by
  have hin : sc.inFlow = true :=
    L4YAML.Proofs.StreamAccum.inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)
  obtain ⟨sp, c, h_pre, -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  have hfl : sp.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel sc sp c h_pre
  have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rw [hfl]; exact hin
  have hadp : sp.allowDirectives = false := by
    rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc sp c h_pre]
    exact h_ad
  have hd := L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine sc sp c h_pre
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · exact absurd h_d (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
      sp s' c hinp hadp)
  have h3 : sa.inFlow = true ∧ sa.docStartLine = sc.docStartLine := by
    rcases hsa with rfl | rfl
    · exact ⟨hinp, hd⟩
    · exact ⟨hinp, hd⟩
  rcases h_d with h_d | h_d | h_d
  · exact (flowInd_doc h_d).trans h3.2
  · exact (blockInd_doc h3.1 h_d).trans h3.2
  · exact (L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_docStartLine _ _ _ h_d).trans h3.2

/-- The base open's result reads the `---` line its landing read. -/
lemma open_doc {sc s' p : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (p, c))) : s'.docStartLine = p.docStartLine :=
  (flowInd_doc (open_flow h_ok h0 h1 h_pre)).trans (by unfold adOf; split <;> rfl)

/-- A step of the scan's path returns to no earlier line. -/
lemma step_line {input : String} {sc s' : ScannerState} (path : ScanPrefix input sc)
    (h_ok : scanNextToken sc = .ok (some s')) : sc.line ≤ s'.line := by
  obtain ⟨a, ha⟩ := corr_of_prefix path
  obtain ⟨b, hb⟩ := corr_of_prefix (path.step h_ok)
  exact line_le_of_corr ha hb (scanNextToken_input ha h_ok)
    (Nat.le_of_lt (L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress sc s' h_ok))

/-- The path keeps what its open owed and that its landing is behind every later line. -/
lemma path_line {P : ScannerState → Prop} {input : String} {sc : ScannerState}
    (h : KeyOpenPathOn P input sc) (n : Nat) (hn : sc.line ≤ n)
    (d : Option Nat) (hd : sc.docStartLine = d) :
    KeyOpenPathOn (fun p => P p ∧ Owed input p ∧ p.line ≤ n ∧ p.docStartLine = d) input sc := by
  induction h with
  | opened path h_ok h0 h1 hp hr hP =>
    exact .opened path h_ok h0 h1 hp hr
      ⟨hP, ⟨_, _, path, h0, hp, hr, _, h_ok, h1⟩, Nat.le_trans (open_line path h_ok h0 h1 hp) hn,
        (open_doc h_ok h0 h1 hp).symm.trans hd⟩
  | step hprev h_ok h1 h1' ih =>
    obtain ⟨-, -, -, -, -, -, -, -, -, had, -⟩ := hprev.base
    exact (ih (Nat.le_trans (step_line hprev.base.1 h_ok) hn)
      ((flow_doc h_ok h1 had).symm.trans hd)).step h_ok h1 h1'

/-- **`CloseLine` holds** (item 960).  Proved here, on the test tree; the library gains no line. -/
lemma closeLine (input : String) : CloseLine input := by
  intro P sc s' C hk
  obtain ⟨-, -, -, -, -, -, -, -, -, had, -⟩ := hk.base
  obtain ⟨_, p, _, _, _, ⟨hP, hO, hl, hd⟩, he, hiv, hin⟩ :=
    (path_line hk s'.line (step_line C.2.2.2.1 C.1) s'.docStartLine
      (flow_doc C.1 C.2.1 had).symm).close C.1 C.2.2.1
  exact ⟨p, hO, hP, he, hiv, hin, hl, hd.symm⟩

/-! ## `SavedOff` and `UnsavedOff`, priced: each reduced to its opens with the `:` on the open's line

Route compiles, not a payment; `SavedOnLine` and `UnsavedOnLine` are OPEN. -/

/-- `RefusedOn` where the restored key and the `:` both stand on the open's landing line. -/
def RefusedOnLine (P : ScannerState → Prop) (input : String) : Prop :=
  ∀ p s' q s'', Owed input p → P p → ScanPrefix input s' → s'.flowLevel = 0 →
    s'.simpleKey = p.simpleKey → s'.implicitValueLine = p.implicitValueLine → s'.indents = p.indents →
    s'.docStartLine = p.docStartLine →
    scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
    q.simpleKey = s'.simpleKey → q.simpleKey.possible = true → q.line = p.line →
    p.simpleKey.pos.line = p.line → KeyKept q → False

/-- OPEN.  `SavedOff`'s opens with the `:` on the open's line (`--- [a]: b`, `⇥[a]: b`). -/
def SavedOnLine (input : String) : Prop :=
  RefusedOnLine (fun p => p.simpleKeyAllowed = true ∧ ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input

/-- OPEN.  `UnsavedOff`'s opens with the `:` on the open's line (`- &x b: &y⏎  !u [c]: d`). -/
def UnsavedOnLine (input : String) : Prop :=
  RefusedOnLine (fun p => p.simpleKeyAllowed = false ∧ p.implicitValueLine ≠ some p.line) input

/-- The key a base open stacks stands on no later line than its landing; `RefusedOn`'s `:` confirms
it on its own line, so the `:` stands on the open's line. -/
lemma refusedOn_of_line {P : ScannerState → Prop} {input : String} (h : RefusedOnLine P input) :
    RefusedOn P input := by
  intro p s' q s'' hO hP path' h0' he hiv hind hline hdoc hq hi hqk hposs h_cl h_kk
  obtain ⟨sc0, c, path0, h00, hp0, hr0⟩ := hO
  have h_kp : p.simpleKey.pos.line ≤ p.line := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp0 with h | h
    · rw [h.2]; exact Nat.le_refl _
    · have hb := (bundle_of_prefix path0).cf.key (by rw [← h, ← he, ← hqk]; exact hposs)
      unfold L4YAML.Proofs.ColFloor.Behind at hb
      have := preprocess_line_ge hp0
      rw [h]; omega
  have h_ql := preprocess_line_ge hq
  rw [hqk, he] at h_cl
  exact h p s' q s'' ⟨sc0, c, path0, h00, hp0, hr0⟩ hP path' h0' he hiv hind hdoc hq hi hqk hposs
    (by omega) (by omega) h_kk

lemma savedOff_of_line {input : String} (h : SavedOnLine input) : SavedOff input := refusedOn_of_line h
lemma unsavedOff_of_line {input : String} (h : UnsavedOnLine input) : UnsavedOff input := refusedOn_of_line h

/-- Route compiles, not a payment: `SideCloseKeyRest` off the two OPEN facts, `CloseLine` proved. -/
lemma sides_of_lines {input : String} (S : SavedOnLine input) (U : UnsavedOnLine input) :
    SideCloseKeyRest input :=
  sides_of_goals (closeLine input) (savedOff_of_line S) (unsavedOff_of_line U)

end Tests.AdversarialInstantiation.P960
-- SavedOnLineRows.lean 17,19;350,519;620,656;1048,1233;1529,1612;1701,1738;1866,1911;1944,2029;2145,2250;2372,2528
namespace Tests.AdversarialInstantiation.SavedOnLineRows
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
/-! ## The skeleton: `SavedOnLine` by disjunct (route compiles, not a payment; four OPEN) -/

open P957 P960
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.CouplingBridge

/-- A landing a base open owed the key's state at, by the side `R` of the park and the landing. -/
def OwedBy (R : ScannerState → ScannerState → Prop) (input : String) (p : ScannerState) : Prop :=
  ∃ sc0 c, ScanPrefix input sc0 ∧ sc0.flowLevel = 0 ∧
    scanNextToken_preprocess sc0 = .ok (some (p, c)) ∧ R sc0 p ∧
    ∃ s1, scanNextToken sc0 = .ok (some s1) ∧ 1 ≤ s1.flowLevel

/-- `SavedOnLine` with the open owed by `R` alone. -/
def SavedOnLineBy (R : ScannerState → ScannerState → Prop) (input : String) : Prop :=
  ∀ p s' q s'', OwedBy R input p →
    (p.simpleKeyAllowed = true ∧ ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) → ScanPrefix input s' → s'.flowLevel = 0 →
    s'.simpleKey = p.simpleKey → s'.implicitValueLine = p.implicitValueLine → s'.indents = p.indents →
    s'.docStartLine = p.docStartLine →
    scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
    q.simpleKey = s'.simpleKey → q.simpleKey.possible = true → q.line = p.line →
    p.simpleKey.pos.line = p.line → KeyKept q → False

/-- A side of `KeyOpenOwed` with what the open owes behind a property's step, which `KeyOpenOwed`
states beside every side.  Kept so that no side asks more than `Owed` gives; no row needs it. -/
def Side (input : String) (R : ScannerState → ScannerState → Prop) (sc p : ScannerState) : Prop :=
  R sc p ∧ (PropStepClear input sc → PropOpenOwed sc p)

/-- The landing stands off every level's column. -/
def OffLevel (p : ScannerState) : Prop :=
  (¬ ∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∧ ¬ SeqTop p

/-- **The measured sample: `directivesPresent` at a base open is empty.**  The flow dispatch runs
only behind `scanNextToken_checkNoPendingDirectives` (`step_kind`'s flow side says so), and the
preprocess keeps the flag. -/
lemma savedOnLine_directives (input : String) :
    SavedOnLineBy (fun sc _ => sc.directivesPresent = true) input := by
  intro p _ _ _ ⟨sc0, c, _, h0, hp, hd, s1, h_ok, h1⟩
  obtain ⟨p', c', hp', hk⟩ := step_kind h_ok
  obtain ⟨rfl, rfl⟩ : p' = p ∧ c' = c := by simpa using hp'.symm.trans hp
  have hdp := L4YAML.Proofs.ScanStrictCoupling.preprocess_some_directivesPresent hp
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
  have hfa : (adOf p').flowLevel = sc0.flowLevel := by rw [adOf_flowLevel, hfl]
  rcases hk with ⟨-, -, -, hdir⟩ | hm | ⟨hf, -⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have := L4YAML.Proofs.ScannerCorrectness.scanDirective_preserves_flowLevel _ _ hdir; omega
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · have := L4YAML.Proofs.ScannerCorrectness.scanDocumentStart_preserves_flowLevel p'; omega
    · have := L4YAML.Proofs.ScannerCorrectness.scanDocumentEnd_preserves_flowLevel _ _ hm; omega
  · rw [hdp, hd] at hf; cases hf
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
    unfold adOf at hfa; omega
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    unfold adOf at hfa; omega

/-- **`SavedOnLine` off its four open disjuncts.**  A reduction: `directivesPresent` is the proved
sample, the `&`/`!` side of `KeyResidue` contradicts its own branch of `KeyOpenResidue` (it asks for
the level the branch denies); none of the four is proved. -/
lemma savedOnLine_of_disjuncts {input : String}
    (W : SavedOnLineBy (Side input fun sc p => KeyWhiteRun sc p ∧ (OffLevel p → CompactGuard sc p)) input)
    (F : SavedOnLineBy (Side input fun sc p => OpenFinished ⟨input.toList, 0⟩ sc ∧ OffLevel p) input)
    (S : SavedOnLineBy (Side input fun sc p => (∃ sp, ScannerSurfCorr sc sp ∧ sp.col = 0 ∧ sc.allowDirectives = false) ∧
      OffLevel p) input)
    (L : SavedOnLineBy (Side input fun _ p => (p.col : Int) ≤ p.currentIndent ∧ OffLevel p) input) :
    SavedOnLine input := by
  intro p s' q s'' ⟨sc0, c, path, h0, hp, hr, hs⟩
  rcases hr with hd | ⟨hres, ho⟩
  · exact savedOnLine_directives input p s' q s'' ⟨sc0, c, path, h0, hp, hd, hs⟩
  rcases hres with ⟨hres', hw⟩ | ⟨hn1, hn2, hk | hl⟩
  · exact W p s' q s'' ⟨sc0, c, path, h0, hp, ⟨⟨hw, fun h => (hres'.elim h.1 h.2).elim⟩, ho⟩, hs⟩
  · rcases hk with f | st | ⟨w, g⟩ | ⟨-, -, hm⟩
    · exact F p s' q s'' ⟨sc0, c, path, h0, hp, ⟨⟨f, hn1, hn2⟩, ho⟩, hs⟩
    · exact S p s' q s'' ⟨sc0, c, path, h0, hp, ⟨⟨st, hn1, hn2⟩, ho⟩, hs⟩
    · exact W p s' q s'' ⟨sc0, c, path, h0, hp, ⟨⟨w, fun _ => g⟩, ho⟩, hs⟩
    · exact absurd hm hn1
  · exact L p s' q s'' ⟨sc0, c, path, h0, hp, ⟨⟨hl, hn1, hn2⟩, ho⟩, hs⟩

/-! ## The four open facts, each split at the landing (skeletons; nothing proved)

The `:` of `SavedOnLine` is refused by one of two reads at the landing: the `---` marker on its line
(`scanValueValidate`, `contentOnDocumentStartLine`) or a tab in the white run in front of the saved
key (`scanValueIndentTabCheck`, `tabInIndentation`).  `ColonRefused` is the consumer, shared by the
four; `LandingReads R` is the producer for the side `R`: an owed open by `R` that saved its key on
its own line reads one of the two, or does not exist. -/

/-- What the `:` reads at the landing of a saved key. -/
def ColonReads (input : String) (p : ScannerState) : Prop :=
  p.markerOnLine = true ∨
    ScannerState.hasTabInPrecedingWhitespaceLoop input p.simpleKey.pos.offset p.simpleKey.pos.offset = true

/-- The consumer, PROVED by item 979 (`colonRefused`).  Narrowed to a key on the `:`'s line: with the
key on an earlier line the tab read is refused as a multi-line implicit key, which is outside this
statement and has no lemma found by search.  `KeyKept` is not a hypothesis: neither half reads it. -/
def ColonRefused (input : String) : Prop :=
  ∀ p s' q s'', ColonReads input p → ScanPrefix input s' → s'.flowLevel = 0 →
    s'.simpleKey = p.simpleKey → s'.docStartLine = p.docStartLine →
    scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
    q.simpleKey = s'.simpleKey → q.simpleKey.possible = true → q.line = p.line →
    q.simpleKey.pos.line = q.line → False

/-- A state of the scan holds the input. -/
lemma input_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    s.input = input := by
  induction path with
  | seed => exact (L4YAML.Proofs.CursorReplay.scanSeed_cur input).2
  | step hp hs ih =>
    obtain ⟨sp, hc⟩ := corr_of_prefix hp
    rw [scanNextToken_input hc hs, ih]

/-- The marker's refusal as the sample needs it: no library lemma states it; proved below (`markerRefuses`). -/
def MarkerRefuses : Prop :=
  ∀ s : ScannerState, scanValueValidate s = .ok () → s.inFlow = false → s.markerOnLine = false

/-- The measured sample (item 979): `ColonRefused` from the marker's refusal.  The tab side is the
library's `scanValue_tab_keyrun_ne`. -/
lemma colonRefused_of_marker (hM : MarkerRefuses) (input : String) : ColonRefused input := by
  intro p s' q s'' hR path' h0' he hdoc hq hi hqk hposs h_cl h_kl
  have hv := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hi.2
  generalize hq' : (if q.allowDirectives then
    { q with allowDirectives := false, documentEverStarted := true } else q) = q' at hv
  have hf : q'.inFlow = false := by
    have := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel s' q ':' hq
    subst hq'; unfold ScannerState.inFlow; split <;> simp <;> omega
  have hk : q'.simpleKey = q.simpleKey := by subst hq'; split <;> rfl
  have hl : q'.line = q.line := by subst hq'; split <;> rfl
  rcases hR with hm | ht
  · have hd : q'.docStartLine = p.docStartLine := by
      rw [← hdoc, ← L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine s' q ':' hq]
      subst hq'; split <;> rfl
    obtain ⟨h_fl, _, h_ln, _⟩ := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_scan_fields q'
    have := hM _ (L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok hv) (by rw [h_fl]; exact hf)
    have hc : (scanValueClearKey q').docStartLine = q'.docStartLine := by
      unfold scanValueClearKey; split <;> (try split) <;> (try split) <;> rfl
    unfold ScannerState.markerOnLine at this hm
    rw [hc, h_ln, hd, hl, h_cl, hm] at this
    exact absurd this (by simp)
  · have hin : q'.input = input := by
      rw [← input_of_prefix path', ← L4YAML.Proofs.TabIndentBridge.preprocess_input hq]
      subst hq'; split <;> rfl
    exact L4YAML.Proofs.StreamAccum.scanValue_tab_keyrun_ne hf (by rw [hk]; exact hposs)
      (by rw [hk, hl]; exact h_kl) (by rw [hin, hk, hqk, he]; exact ht) hv

/-- The marker's refusal, off the validate's join points one at a time (inlining them all at once
exceeds `simp`'s step limit).  Moves to the library with its caller at payment. -/
lemma markerRefuses : MarkerRefuses := by
  intro s h hf
  cases hm : s.markerOnLine with
  | false => rfl
  | true =>
    unfold scanValueValidate at h
    extract_lets a b c d e f g k at h
    iterate 8
      all_goals ((repeat' split at h) <;> first
        | (simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h; done)
        | simp only [a] at h | simp only [b] at h | simp only [c] at h | simp only [d] at h
        | simp only [e] at h | simp only [f] at h | simp only [g] at h | simp only [k] at h | skip)
    all_goals simp_all

/-- `ColonRefused`, proved (item 979).  `SavedOnLine` still waits for the four producers. -/
lemma colonRefused (input : String) : ColonRefused input := colonRefused_of_marker markerRefuses input

/-- OPEN, the producer for the side `R`. -/
def LandingReads (R : ScannerState → ScannerState → Prop) (input : String) : Prop :=
  ∀ p, OwedBy R input p → (p.simpleKeyAllowed = true ∧ ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) →
    p.simpleKey.pos.line = p.line → ColonReads input p

/-- A side of `SavedOnLine` off its consumer and its producer. -/
lemma savedOnLineBy_of_reads {R : ScannerState → ScannerState → Prop} {input : String}
    (hC : ColonRefused input) (hL : LandingReads R input) : SavedOnLineBy R input := by
  intro p s' q s'' hO hP path' h0' he _ _ hdoc hq hi hqk hposs h_cl h_kl _
  exact hC p s' q s'' (hL p hO hP h_kl) path' h0' he hdoc hq hi hqk hposs h_cl
    (by rw [hqk, he, h_cl]; exact h_kl)

/-- The white run / tab side.  Would read `KeyWhiteRun`'s two shapes: the tab shape gives the tab
read off `GStar SSWhite` and the corr of the landing; the park's-line shape with `CompactGuard`
gives `RunTab` (a tab again) or a park not behind an entry.  Missing: at a park behind neither an
entry nor a finished node, that the last token is `---` on the landing's line
(`MarkerLine.of_docStart` is its only library relative), and the saved key standing at the landing. -/
def WhiteReads (input : String) : Prop :=
  LandingReads (Side input fun sc p => KeyWhiteRun sc p ∧ (OffLevel p → CompactGuard sc p)) input

/-- The finished-node side, off a level's column.  Expected empty: behind a finished node a saved
key right of the level is refused by the open's own step (`invalidBareDocument` in the rows).
Would read `OpenFinished`'s `FinishedLast`, `step_kind`'s flow side.  Missing: an inversion of the
flow open's dispatch to its bare-document check; nothing in the library states it. -/
def FinishedReads (input : String) : Prop :=
  LandingReads (Side input fun sc p => OpenFinished ⟨input.toList, 0⟩ sc ∧ OffLevel p) input

/-- The line-start side, off a level's column.  Expected empty for the same reason as the
finished-node side when the park is behind a node; behind `---` or a directive's end the landing
reads the marker.  Missing: the same inversion, and the park's last token by cases. -/
def StartReads (input : String) : Prop :=
  LandingReads (Side input fun sc p => (∃ sp, ScannerSurfCorr sc sp ∧ sp.col = 0 ∧ sc.allowDirectives = false) ∧
    OffLevel p) input

/-- The at-or-left side, off a level's column.  Expected empty: the open's preprocess unwinds the
levels right of the landing, so the landing at or left of the level stands at a level's column, at
a sequence level's column or left of every level (the root).  Would read the unwind's shape
(`preprocess_some_savedKey_shape`, the `levelsOf` lemmas).  Missing: the root case, a landing left
of every level with a key saved. -/
def LeftReads (input : String) : Prop :=
  LandingReads (Side input fun _ p => (p.col : Int) ≤ p.currentIndent ∧ OffLevel p) input

/-- **`SavedOnLine` off five open facts**: the consumer and one producer per side.  Route compiles,
not a payment. -/
lemma savedOnLine_of_reads {input : String} (hC : ColonRefused input) (W : WhiteReads input)
    (F : FinishedReads input) (S : StartReads input) (L : LeftReads input) : SavedOnLine input :=
  savedOnLine_of_disjuncts (savedOnLineBy_of_reads hC W) (savedOnLineBy_of_reads hC F)
    (savedOnLineBy_of_reads hC S) (savedOnLineBy_of_reads hC L)

/-! ## The measured sample (item 980): `WhiteReads` off its park's-line shape -/

/-- A base landing that keeps the flag saved its key at the cursor (`preprocess_saved_key_line_post`
for the offset). -/
lemma saved_at_landing {sc p : ScannerState} {c : Char} (h_a : p.simpleKeyAllowed = true)
    (h_noflow : p.inFlow = false) (h : scanNextToken_preprocess sc = .ok (some (p, c))) :
    p.simpleKey.pos.offset = p.offset := by
  obtain ⟨s_u, s_skip, _, h_save, _⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have h_fl : s_u.inFlow = false := by
    rw [← L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_inFlow s_u,
      ← L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow, ← h_save]; exact h_noflow
  have h_al : s_u.simpleKeyAllowed = true := by
    cases h_s : s_u.simpleKeyAllowed with
    | true => rfl
    | false =>
      rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed h_s, h_s] at h_a
      exact absurd h_a (by simp)
  rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
    L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_offset]
  unfold saveSimpleKey
  rw [ite_eq_right (by simp [h_fl]), ite_eq_left h_al]
  rfl

/-- The park's-line shape of `KeyWhiteRun`: the park off column 0, the landing across white space. -/
def ParkLine (sc p : ScannerState) : Prop :=
  ∃ sp_scan sp_prep, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr p sp_prep ∧
    GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0

/-- The white side's park's-line shape reads the marker or a tab in the run. -/
def ParkLineReads (input : String) : Prop :=
  LandingReads (Side input fun sc p => ParkLine sc p ∧ (OffLevel p → CompactGuard sc p)) input

/-- Its off-level half: `CompactGuard` holds.  The side is read off the library's `KeyOpenResidue`:
at a level's column (`(∃ ks, levelsOf s_prep = .map s_prep.col :: ks) ∨ SeqTop s_prep`)
`KeyStayResidue`, which is `KeyWhiteRun sc s_prep` alone; off one, `KeyResidue`, whose white
disjunct is `KeyWhiteRun sc s_prep ∧ CompactGuard sc s_prep` (the others: `OpenFinished`, a park at
a line's start, a property at a level), or a landing at or left of the top level.  READ here:
`KeyWhiteRun`'s park's-line shape (`sp_l = sp_scan ∧ sp_scan.col ≠ 0`) with `CompactGuard`.
DROPPED: the tab shape (proved apart, `whiteReads_of_parkLine`) and the at-a-level case, where the
library gives no `CompactGuard` (`ParkLineAt`, unreached).  Item 967's first extraction dropped
`CompactGuard` itself and was false at `- [a]: b`. -/
def ParkLineOff (input : String) : Prop :=
  LandingReads (Side input fun sc p => ParkLine sc p ∧ OffLevel p ∧ CompactGuard sc p) input

/-- OPEN, and unreached by every row (a search): its at-a-level half, where the statement asks no
`CompactGuard`. -/
def ParkLineAt (input : String) : Prop :=
  LandingReads (Side input fun sc p => ParkLine sc p ∧ ¬ OffLevel p) input

lemma parkLine_of_split {input : String} (hO : ParkLineOff input) (hA : ParkLineAt input) :
    ParkLineReads input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨hs, hg⟩, ho⟩, hs1⟩ hP hkl
  by_cases hoff : OffLevel p
  · exact hO p ⟨sc0, c, path, h0, hp, ⟨⟨hs, hoff, hg hoff⟩, ho⟩, hs1⟩ hP hkl
  · exact hA p ⟨sc0, c, path, h0, hp, ⟨⟨hs, hoff⟩, ho⟩, hs1⟩ hP hkl

lemma lineBreaks_whites (pre : List Char) : ∀ ws : List Char, (∀ c ∈ ws, c = ' ' ∨ c = '\t') →
    lineBreaks (pre ++ ws) = lineBreaks pre := by
  intro ws
  induction ws using chars_snoc_induction with
  | h0 => simp
  | hs l a ih =>
    intro h
    rw [← List.append_assoc, lineBreaks_snoc, ih (fun c hc => h c (by simp [hc]))]
    rcases h a (by simp) with rfl | rfl <;> simp

/-- Two cursors of one input a white run apart are on one line (`ScannerSurfCorr.line_col`). -/
lemma line_of_whites {sc p : ScannerState} {a b : SurfPos} (h₁ : ScannerSurfCorr sc a)
    (h₂ : ScannerSurfCorr p b) (h_in : p.input = sc.input) (hws : GStar SSWhite a b) :
    p.line = sc.line := by
  obtain ⟨ws, hch, hwh, -⟩ := L4YAML.Proofs.TabIndentBridge.gstar_sswhite_run hws
  obtain ⟨pre, hpre, -⟩ := h₁.input_prefix
  rw [(h₁.line_col pre hpre).2.2.2.1,
    (h₂.line_col (pre ++ ws) (by rw [h_in, hpre, hch, List.append_assoc])).2.2.2.1,
    lineBreaks_whites pre ws hwh]

/-- OPEN, what the sample stops on: a base scan state off column 0 whose landing is on its line with
the key allowed has an entry last behind the directives, or stands on an implicit value's line, or
on `---`'s line.  Without the landing it is false at accepted inputs (`...⏎[a]`, `%YAML 1.2⏎---⏎[a]`,
`a: |⏎ x⏎ [b]: c`; the rows); without the landing's character it is false at refused inputs (a block
scalar stopped by a non-printable character or a BOM, `|⏎ x\x01`; the rows).  The character is
`open_step_bracket`'s, whose conclusion is `sc.directivesPresent = false ∧ ∀ s_prep c,
scanNextToken_preprocess sc = .ok (some (s_prep, c)) → OpenLanding c`.  READ: `OpenLanding c`.
DROPPED: `sc.directivesPresent = false` — the three disjuncts do not speak of it and no row needs it
(item 967 proved that side empty); the first extraction dropped the character too, which was the loss. -/
def ParkToken (input : String) : Prop :=
  ∀ sc p c, L4YAML.Proofs.StreamContinuation.CanStep sc → ScanPrefix input sc → sc.flowLevel = 0 → scanNextToken_preprocess sc = .ok (some (p, c)) →
    OpenLanding c → p.line = sc.line → p.simpleKeyAllowed = true → sc.col ≠ 0 →
    (EntryLast sc ∧ sc.allowDirectives = false) ∨ sc.implicitValueLine = some sc.line ∨
      sc.docStartLine = some sc.line

/-- **The measured sample, second part: the off-level half off `ParkToken`.** -/
lemma parkLineOff_of_token {input : String} (hT : ParkToken input) : ParkLineOff input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨⟨a, b, h₁, h₂, hws, hc⟩, hoff, hg⟩, _⟩, s1, hs1, h1⟩ hP hkl
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have hl := line_of_whites h₁ h₂ hin hws
  rcases hT sc0 p c ⟨_, hs1⟩ path h0 hp ((open_step_bracket hs1 h0 h1).2 p c hp) hl hP.1 (by rw [← h₁.col_eq]; exact hc) with ⟨he, hd⟩ | hv | hd
  · right
    obtain ⟨ws, hch, hwh, -⟩ := L4YAML.Proofs.TabIndentBridge.gstar_sswhite_run hws
    by_cases htab : '\t' ∈ ws
    · have hf : p.inFlow = false := by
        have := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc0 p c hp
        unfold ScannerState.inFlow; simp; omega
      have ht := (L4YAML.Proofs.TabIndentBridge.tab_scans_of_run h₂
        (by rw [hin]; exact L4YAML.Proofs.TabIndentBridge.corr_chars_suffix h₁) hch hwh htab).1
      rw [saved_at_landing hP.1 hf hp, ← input_of_prefix path, ← hin]; exact ht
    · exfalso
      rcases hg hd he hoff.1 with hlt | ⟨pre', ws', rest, hi, hb, hb', ht'⟩
      · omega
      · obtain ⟨pre, hpre, hbs⟩ := h₁.input_prefix
        obtain ⟨pre2, hpre2, hbs2⟩ := h₂.input_prefix
        have e1 : pre' = pre := L4YAML.Proofs.CursorReplay.prefix_unique (r := ws' ++ rest)
          (r' := a.chars) (by rw [← hpre, hi, List.append_assoc]) (by rw [hb, hbs])
        have e2 : pre' ++ ws' = pre2 := L4YAML.Proofs.CursorReplay.prefix_unique (r := rest)
          (r' := b.chars) (by rw [← hi, ← hin, hpre2]) (by rw [hb', hbs2])
        have e3 : pre2 = pre ++ ws := List.append_cancel_right (bs := b.chars)
          (by rw [← hpre2, hin, hpre, hch, List.append_assoc])
        rw [e1, e3] at e2
        exact htab (List.append_cancel_left e2 ▸ ht')
  · have hv' : p.implicitValueLine = some p.line := by
      rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine sc0 p c hp, hl]; exact hv
    exact absurd ⟨hv', hP.1⟩ hP.2.1
  · left
    unfold ScannerState.markerOnLine
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine sc0 p c hp, hl, hd]; simp

/-- A landing on the scan state's line with the key allowed: the flag was up at the scan state. -/
lemma allowed_of_line {sc p : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (p, c))) (hl : p.line = sc.line)
    (ha : p.simpleKeyAllowed = true) : sc.simpleKeyAllowed = true := by
  obtain ⟨s_u, s_skip, h_skip, h_save, h_u⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have hl_u : s_u.line = s_skip.line := by
    rcases h_u with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _
  have hls : s_skip.line = sc.line := by
    rw [← hl_u, ← hl, h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  unfold skipToContent at h_skip
  rw [← skipToContentLoop_allowed_of_line_eq _ h_skip hls]
  cases h_s : s_u.simpleKeyAllowed with
  | true => rcases h_u with rfl | rfl
            · exact h_s
            · rwa [L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed] at h_s
  | false =>
    rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
      L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed h_s, h_s] at ha
    exact absurd ha (by simp)

/-- OPEN, where the sample halts: `ParkToken` at a step that is not `---`, the flag at the scan
state.  One arm per step kind (`step_kind`): `%`, `...`, a flow close to the base, a block indicator,
content. -/
def ParkTokenArms (input : String) : Prop :=
  ∀ s sc p c, L4YAML.Proofs.StreamContinuation.CanStep sc → ScanPrefix input s → scanNextToken s = .ok (some sc) → (∀ q, sc ≠ scanDocumentStart q) →
    sc.flowLevel = 0 → scanNextToken_preprocess sc = .ok (some (p, c)) → OpenLanding c →
    p.line = sc.line → sc.simpleKeyAllowed = true → sc.col ≠ 0 →
    (EntryLast sc ∧ sc.allowDirectives = false) ∨ sc.implicitValueLine = some sc.line ∨
      sc.docStartLine = some sc.line

lemma parkToken_of_arms {input : String} (hA : ParkTokenArms input) : ParkToken input := by
  intro sc p c can path h0 hp hb hl ha hc
  cases path with
  | seed => exact absurd (by delta StreamBridge.scanSeed; split <;> rfl) hc
  | step hprev hs =>
    by_cases hm : ∃ q, sc = scanDocumentStart q
    · obtain ⟨q, rfl⟩ := hm
      exact .inr (.inr (L4YAML.Proofs.StreamAccum.scanDocumentStart_docStartLine q))
    · exact hA _ sc p c can hprev hs (fun q h => hm ⟨q, h⟩) h0 hp hb hl (allowed_of_line hp hl ha) hc

/-- **The measured sample: `WhiteReads` off `ParkLineReads`.**  The tab shape of `KeyWhiteRun` reads
the tab: the run is in front of the landing, where the key is saved. -/
lemma whiteReads_of_parkLine {input : String} (hPL : ParkLineReads input) : WhiteReads input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨hw, hg⟩, ho⟩, hs⟩ hP hkl
  obtain ⟨sp_scan, sp_prep, sp_l, h₁, h₂, hws, ⟨rfl, hc⟩ | ⟨-, hsuf, htab⟩⟩ := hw
  · exact hPL p ⟨sc0, c, path, h0, hp, ⟨⟨⟨_, _, h₁, h₂, hws, hc⟩, hg⟩, ho⟩, hs⟩ hP hkl
  · right
    obtain ⟨ws, hrun, hwh, htab'⟩ := L4YAML.Proofs.TabIndentBridge.located_tab_run htab
    have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
    have hf : p.inFlow = false := by
      have := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel sc0 p c hp
      unfold ScannerState.inFlow; simp; omega
    have ht := (L4YAML.Proofs.TabIndentBridge.tab_scans_of_run h₂
      (by rw [hin]; exact hsuf.trans (L4YAML.Proofs.TabIndentBridge.corr_chars_suffix h₁)) hrun hwh htab').1
    rw [saved_at_landing hP.1 hf hp, ← input_of_prefix path, ← hin]; exact ht

/-! ### The content arm (item 981's sample) -/

/-- A content step that is not a block scalar leaves the key not allowed. -/
lemma content_flag {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent s c = .ok s') (hb : ¬ (c = '|' ∨ c = '>')) :
    s'.simpleKeyAllowed = false := by
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (simp at h; done)
  all_goals try (simp only [Except.ok.injEq] at h)
  all_goals try subst h
  all_goals try dsimp only
  all_goals first
    | exact L4YAML.Proofs.EntryBoundaryLayout.scanAnchorOrAlias_simpleKeyAllowed_false ‹_›
    | exact L4YAML.Proofs.EntryBoundaryLayout.scanTag_simpleKeyAllowed_false ‹_›
    | exact L4YAML.Proofs.StreamAccum.scanDoubleQuoted_simpleKeyAllowed_false ‹_›
    | exact L4YAML.Proofs.StreamAccum.scanSingleQuoted_simpleKeyAllowed_false ‹_›
    | exact L4YAML.Proofs.StreamAccum.scanPlainScalar_simpleKeyAllowed_false ‹_›
    | (rename_i hc _; exact absurd (by simpa using hc) hb)

/-- A landing on the scan state's line, off column 0, is across white space only and heads the rest. -/
def SameLineWhites (input : String) : Prop :=
  ∀ sc p c sp, L4YAML.Proofs.StreamContinuation.CanStep sc → ScanPrefix input sc → ScannerSurfCorr sc sp →
    scanNextToken_preprocess sc = .ok (some (p, c)) → p.line = sc.line → sc.col ≠ 0 →
    ∃ sp', GStar SSWhite sp sp' ∧ sp'.chars.head? = some c

/-- `SameLineWhites`, off `preprocess_some_ssl_comments_anyCol`, whose conclusion is: a left disjunct
`SSLCommentsFrom sp sp_mid ∧ sp_mid.col = 0 ∧ (SSLComments sp sp_mid ∨ CommentOk sc) ∧ (fresh save,
flag, floor)` or a right one `sp_mid = sp ∧ (line, tokens, stack and key kept)`; then
`GStar SSWhite sp_mid sp_ws ∧ GOpt SCNbCommentText sp_ws sp_prep ∧ ScannerSurfCorr s_prep sp_prep ∧
(sp_prep = sp_ws ∨ s_prep.peek? = none) ∧ LandingTabFacts …`.  READ: the walk and `sp_mid = sp`, the
white run, the comment, the correspondence, the peek.  NOT READ: `sp_mid.col = 0`, `CommentOk`, the
save/flag/floor, the right disjunct's kept fields, `LandingTabFacts` — none speaks of the line.  The
left disjunct puts a break between the two cursors (`not_breakBetween_of_line`) or ends the input. -/
lemma sameLineWhites (input : String) : SameLineWhites input := by
  intro sc p c sp can path hcorr hp hl hc
  obtain ⟨sp_mid, sp_ws, sp_prep, hd, hws, hcmt, hcp, hpk, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc sp p c hcorr hp
  have hpeek := L4YAML.Proofs.StreamAccum.preprocess_some_peek hp
  rw [L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcp] at hpeek
  rcases hd with ⟨hf, h0, -⟩ | ⟨rfl, -⟩
  · exfalso
    have hsuf : sp_prep.chars <:+ sp_mid.chars := by
      refine List.IsSuffix.trans ?_ (L4YAML.Proofs.SurfaceSpan.gstar_suffix
        (fun _ _ => L4YAML.Proofs.SurfaceSpan.sswhite_suffix) hws)
      cases hcmt with
      | none => exact List.suffix_refl _
      | some _ h => exact L4YAML.Proofs.SurfaceSpan.scNbCommentText_suffix h
    have hbe : L4YAML.Proofs.SurfaceSpan.BreakBetween sp sp_mid ∨ atEnd sp_mid := by
      rcases hf with hssl | ⟨-, sp_cmt, sp_brk, hct, hbc, hst⟩
      · rcases L4YAML.Proofs.SurfaceSpan.sslComments_inline_or_breakOrEnd hssl with ⟨-, hz⟩ | h
        · exact absurd (hcorr.col_eq ▸ hz) hc
        · exact h
      · exact L4YAML.Proofs.SurfaceSpan.breakOrEnd_extend_left
          (L4YAML.Proofs.SurfaceSpan.scNbCommentText_suffix hct)
          (L4YAML.Proofs.SurfaceSpan.breakOrEnd_extend_right
            (L4YAML.Proofs.SurfaceSpan.gstar_suffix (fun _ _ => L4YAML.Proofs.SurfaceSpan.slComment_suffix) hst)
            (L4YAML.Proofs.SurfaceSpan.sbComment_breakOrEnd hbc))
    rcases L4YAML.Proofs.SurfaceSpan.breakOrEnd_extend_right hsuf hbe with hb | he
    · exact not_breakBetween_of_line hcorr hcp (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)
        (Nat.le_of_eq hl) hb
    · simp [atEnd] at he; rw [he] at hpeek; cases hpeek
  · rcases hpk with rfl | hn
    · exact ⟨sp_prep, hws, hpeek⟩
    · rw [L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcp, hpeek] at hn; cases hn

/-- The content arm of `ParkTokenArms`: no content step is in it. -/
lemma contentArm {input : String} {s sc p : ScannerState} {c : Char} [L4YAML.Proofs.StreamContinuation.CanStep sc]
    (path : ScanPrefix input s) (hs : scanNextToken s = .ok (some sc))
    {q : ScannerState} {d : Char} (hd : scanNextToken_dispatchContent q d = .ok sc)
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hb : OpenLanding c)
    (hl : p.line = sc.line) (ha : sc.simpleKeyAllowed = true) (hc : sc.col ≠ 0) : False := by
  by_cases hbs : d = '|' ∨ d = '>'
  · obtain ⟨sp, hcorr⟩ := corr_of_prefix (path.step hs)
    rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_blockScalar_restOffLine hbs hcorr.end_eq hd
      with h0 | hoff
    · exact hc h0
    · obtain ⟨sp', hws, hh⟩ := sameLineWhites input sc p c sp inferInstance (path.step hs) hcorr hp hl hc
      have := (hoff.to_surface hcorr).across_whites hws hh
        (by rcases hb with rfl | rfl <;> decide)
      rcases hb with rfl | rfl <;> rcases this with h | h <;> revert h <;> decide
  · rw [content_flag hd hbs] at ha; cases ha

def Checks (sc p : ScannerState) : Prop :=
  scanNextToken_checkDanglingNode sc p = .ok () ∧ scanNextToken_checkBareDocument p = .ok ()

/-- OPEN, the shared inversion: an open's step that passed, passed both checks.  The library states
both converses, `scanNextToken_ok_checkDanglingNode` and `scanNextToken_ok_checkBareDocument` (the
second asks that the structural dispatch declined, `scanNextToken_dispatchStructural p c = .ok none`,
which a step into a flow collection gives; no lemma found by search).  Both resolve under
`L4YAML.Proofs.EmitterScannability`. -/
def OpenChecks (input : String) : Prop :=
  ∀ sc p c s1, ScanPrefix input sc → sc.flowLevel = 0 → scanNextToken_preprocess sc = .ok (some (p, c)) →
    scanNextToken sc = .ok (some s1) → 1 ≤ s1.flowLevel → Checks sc p

/-- A side with the checks beside it: what each of the three is left to refute or read. -/
def CheckedReads (R : ScannerState → ScannerState → Prop) (input : String) : Prop :=
  LandingReads (fun sc p => R sc p ∧ Checks sc p) input

/-- Route: a side off the shared inversion and its checked form.  Compiles; not a payment. -/
lemma reads_of_checks {R : ScannerState → ScannerState → Prop} {input : String}
    (hC : OpenChecks input) (hR : CheckedReads R input) : LandingReads R input := by
  intro p ⟨sc0, c, path, h0, hp, hr, s1, hs1, h1⟩ hP hkl
  exact hR p ⟨sc0, c, path, h0, hp, ⟨hr, hC sc0 p c s1 path h0 hp hs1 h1⟩, s1, hs1, h1⟩ hP hkl

/-- OPEN ×3: the finished-node, line-start and at-or-left sides, each with the checks. -/
def FinishedChecked (input : String) : Prop :=
  CheckedReads (Side input fun sc p => OpenFinished ⟨input.toList, 0⟩ sc ∧ OffLevel p) input
def StartChecked (input : String) : Prop :=
  CheckedReads (Side input fun sc p => (∃ sp, ScannerSurfCorr sc sp ∧ sp.col = 0 ∧ sc.allowDirectives = false) ∧
    OffLevel p) input
def LeftChecked (input : String) : Prop :=
  CheckedReads (Side input fun _ p => (p.col : Int) ≤ p.currentIndent ∧ OffLevel p) input

/-- The three sides off four open facts.  Route compiles; nothing proved. -/
lemma emptySides_of_checks {input : String} (hC : OpenChecks input) (hF : FinishedChecked input)
    (hS : StartChecked input) (hL : LeftChecked input) :
    FinishedReads input ∧ StartReads input ∧ LeftReads input :=
  ⟨reads_of_checks hC hF, reads_of_checks hC hS, reads_of_checks hC hL⟩


/-! ### The sample (item 984) -/

/-- `OpenChecks`, PROVED: both library converses apply once the structural dispatch is read as
declined, which a step into a flow collection gives (`dispatchStructural_preserves_flowLevel`). -/
lemma openChecks (input : String) : OpenChecks input := by
  intro sc p c s1 _ h0 hp hs h1
  have hdn := L4YAML.Proofs.EmitterScannability.scanNextToken_ok_checkDanglingNode hp hs
  have hfv := L4YAML.Proofs.EmitterScannability.scanNextToken_ok_checkFlowValueIndent hp hs
  refine ⟨hdn, L4YAML.Proofs.EmitterScannability.scanNextToken_ok_checkBareDocument hp ?_ hs⟩
  cases h : scanNextToken_dispatchStructural p c with
  | error e =>
    unfold scanNextToken at hs
    simp only [bind, Except.bind, hp, hdn, hfv, h] at hs
    cases hs
  | ok o =>
    cases o with
    | none => rfl
    | some s' =>
      exfalso
      unfold scanNextToken at hs
      simp only [bind, Except.bind, pure, Except.pure, hp, hdn, hfv, h, Except.ok.injEq, Option.some.injEq] at hs
      have := L4YAML.Proofs.ScannerCorrectness.dispatchStructural_preserves_flowLevel _ _ _ h
      have := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp
      subst hs; omega

/-- Behind a node, a landing off a level's column with the key saved on
its line, off a value's line, is refused by the bare-document check. -/
def NodeBare (input : String) : Prop :=
  ∀ sc p c, ScanPrefix input sc → sc.flowLevel = 0 → scanNextToken_preprocess sc = .ok (some (p, c)) →
    OpenLanding c → NodeLast sc → 0 < sc.offset → OffLevel p →
    (p.simpleKeyAllowed = true ∧ ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) → p.simpleKey.pos.line = p.line →
    scanNextToken_checkBareDocument p ≠ .ok ()

/-- The finished side with the checks, off `NodeBare`: the property half is refused by the dangling
check (`StayProp`'s own `danglingNodePos? sc ≠ none` with the key allowed at the landing). -/
lemma finishedChecked_of_nodeBare {input : String} (hN : NodeBare input) : FinishedChecked input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨⟨⟨_, _, _, _, _, hoffs, hlast⟩, hoff⟩, _⟩, hdn, hbd⟩, s1, hs1, h1⟩ hP hkl
  exfalso
  rcases hlast with hn | ⟨_, hne, _, _⟩
  · exact hN sc0 p c path h0 hp ((open_step_bracket hs1 h0 h1).2 p c hp) hn hoffs hoff hP hkl hbd
  · unfold scanNextToken_checkDanglingNode at hdn
    rw [if_pos hP.1] at hdn
    split at hdn
    · cases hdn
    · exact hne ‹_›

/-! ### The sample, continued: `NodeBare` and the finished side -/

/-- Off a level, with the key allowed and off a sequence level's column, no indent sits at the
landing's column. -/
lemma landing_free {input : String} {sc p : ScannerState} {c : Char} (path : ScanPrefix input sc)
    (h0 : sc.flowLevel = 0) (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hoff : OffLevel p) (ha : p.simpleKeyAllowed = true) (hns : ¬ SeqLevelOpen p) :
    (p.indents.any fun e => e.column == (p.col : Int)) = false := by
  have B := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have hbase := L4YAML.Proofs.IndentStackBase.preprocess_base hp B.base
  have hmono := L4YAML.Proofs.IndentStackMono.preprocess_mono hp B.mono
  have hR := L4YAML.Proofs.IndentReplay.repInv_of_prefix path
  have hfl := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp
  have hnic := (L4YAML.Proofs.IndentReplay.RepInv_preprocess sc p c hp (dirInv_of_prefix path).2 hR.2 hR.1).2.2
    (by simp [ScannerState.inFlow, hfl, h0])
  have htop := (L4YAML.Proofs.ColFloor.preprocess_colfloor hp B.cf B.base).floor hnic
  cases hany : (p.indents.any fun e => e.column == (p.col : Int)) with
  | false => rfl
  | true =>
  exfalso
  obtain ⟨e, he, hec⟩ := Array.any_eq_true'.mp hany
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp he
  have hle := hmono.le_last (p.indents.size - 1) (by omega) i hi (by omega)
  have hback : p.indents.back? = some p.indents[p.indents.size - 1] := by
    simp [Array.back?, Array.getElem?_eq_getElem (show p.indents.size - 1 < p.indents.size by omega)]
  have hcol : p.indents[p.indents.size - 1].column = (p.col : Int) := by
    have := beq_iff_eq.mp hec
    have : p.currentIndent = p.indents[p.indents.size - 1].column := by simp [ScannerState.currentIndent, hback]
    omega
  have hsz : 1 < p.indents.size := by
    rcases Nat.lt_or_ge 1 p.indents.size with h | h
    · exact h
    · have h1 : p.indents.size - 1 = 0 := by omega
      have hb : p.indents[0]? = some p.indents[p.indents.size - 1] := by simp [h1]
      rw [hbase] at hb; rw [← Option.some.inj hb] at hcol; simp at hcol
  obtain ⟨l, hl⟩ : ∃ l, levelsOf p = frameOf p.tokens p.indents[p.indents.size - 1] ++ l := by
    have hd : p.indents.toList = p.indents.toList.dropLast ++ [p.indents[p.indents.size - 1]] := by
      have := (List.dropLast_concat_getLast (l := p.indents.toList) (List.ne_nil_of_length_pos (by simp; omega))).symm
      rw [List.getLast_eq_getElem] at this; simpa using this
    unfold levelsOf
    rw [hd, List.drop_append_of_le_length (by simp; omega), List.reverse_append]
    exact ⟨_, rfl⟩
  unfold frameOf at hl
  split at hl
  · rename_i h; simp at h
    exact hoff.2 ⟨l, by rw [hl]; simp [FrameLevel.ofEntry, hcol, h.1]⟩
  · cases hq : p.indents[p.indents.size - 1].isSequence with
    | true => exact hns ⟨ha, _, hback, hq, hcol⟩
    | false => exact hoff.1 ⟨l, by rw [hl]; simp [FrameLevel.ofEntry, hcol, hq]⟩

/-- `NodeBare`, PROVED: the stack is unmoved (`preprocess_indents_eq_of_no_open_level`), so the last
real token is the park's node. -/
lemma nodeBare (input : String) : NodeBare input := by
  intro sc p c path h0 hp hc ⟨t, hbk, ht⟩ _ hoff hP _ hbd
  have B := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have hfree := landing_free path h0 hp hoff hP.1 hP.2.2
  have hfl := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp
  have hnb : ¬ (p.col = 0 ∧ atDocumentBoundary p = true) := by
    rintro ⟨_, hb⟩
    have hpk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hp
    rcases L4YAML.Proofs.ScalarProduction.atDocumentBoundary_peek p hb with h | h <;>
      rcases hc with rfl | rfl <;> simp [hpk] at h
  have hind := L4YAML.Proofs.StreamAccum.preprocess_indents_eq_of_no_open_level hp hnb B.base hfree
  have hsz : 0 < sc.tokens.size := by
    rcases Nat.eq_zero_or_pos sc.tokens.size with h | h
    · simp [Array.back?, h] at hbk
    · exact h
  have hbang : sc.tokens[sc.tokens.size - 1]! = t := by
    rw [Array.back?, Array.getElem?_eq_getElem (by omega)] at hbk
    rw [getElem!_pos sc.tokens _ (by omega)]; exact Option.some.inj hbk
  have hreal : L4YAML.Proofs.FlowAdjacency.LastTokenReal sc.tokens :=
    ⟨hsz, by rw [hbang]; rcases ht with h | h | h <;> (intro hq; simp [hq, YamlToken.isNodeBody] at h)⟩
  have hlast := L4YAML.Proofs.StreamAccum.preprocess_lastRealTokenVal_of_indents_eq hind hreal hp
  rw [hreal.lastRealTokenVal] at hlast
  have hcomp : t.val.completesFlowValue = true := by
    rcases ht with h | h | h
    · cases hv : t.val <;> simp_all [YamlToken.isNodeBody, YamlToken.completesFlowValue]
    · rw [h]; rfl
    · rw [h]; rfl
  unfold scanNextToken_checkBareDocument at hbd
  simp [ScannerState.inFlow, hfl, h0, hP.1, hfree, hlast, hbang, hcomp] at hbd

/-- The finished side of `LandingReads`, PROVED on the test tree (not a payment: no census leaf moves). -/
lemma finishedReads (input : String) : FinishedReads input :=
  reads_of_checks (openChecks input) (finishedChecked_of_nodeBare (nodeBare input))

/-! ### The sample (item 985) -/

/-- A flow step that ends at the base level is a close: the key is not allowed behind it. -/
lemma flow_flag {q sc : ScannerState} {d : Char}
    (h : scanNextToken_dispatchFlowIndicators q d = .ok (some sc)) (h0 : sc.flowLevel = 0) :
    sc.simpleKeyAllowed = false := by
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | cases h; done
    | (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
       first
        | rfl
        | (exfalso; revert h0; simp [scanFlowSequenceStart, scanFlowMappingStart]; done))
    | (rename_i hq _ v hv; simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
       have := L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hv
       simp at hq; omega)

/-- A block-indicator step's last token is the indicator's. -/
lemma indicator_last {q sc : ScannerState} {d : Char}
    (h : scanNextToken_dispatchBlockIndicators q d = .ok (some sc)) :
    ∃ t, sc.tokens.back? = some t ∧ (t.val = .blockEntry ∨ t.val = .key ∨ t.val = .value) := by
  have hemit : ∀ (u : ScannerState) (v : YamlToken), ∃ t, (u.emit v).tokens.back? = some t ∧ t.val = v := by
    intro u v; refine ⟨?_, ?_, ?_⟩
    rotate_left
    · simp only [ScannerState.emit]; exact Array.back?_push
    · rfl
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try (cases h; done)
  all_goals (rename_i v hv; simp only [Except.ok.injEq, Option.some.injEq] at h; subst h)
  · obtain ⟨t, ht, hv'⟩ := hemit _ .blockEntry
    rw [← L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ hv] at ht
    exact ⟨t, ht, .inl hv'⟩
  · obtain ⟨t, ht, hv'⟩ := hemit _ .key
    rw [← L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ hv] at ht
    exact ⟨t, ht, .inr (.inl hv')⟩
  · obtain ⟨t, ht, hv'⟩ := L4YAML.Proofs.IndentReplay.scanValue_tokens _ _ hv
    exact ⟨t, by rw [← Array.getLast?_toList, ht]; simp, .inr (.inr hv')⟩

/-- The block-indicator arm: `-`, `?` and an explicit `:` are `EntryLast`; an implicit `:` sets
`implicitValueLine`. -/
lemma indicatorArm {q sc : ScannerState} {d : Char} (h : IndicatorStep q sc d) :
    (EntryLast sc ∧ sc.allowDirectives = false) ∨ sc.implicitValueLine = some sc.line := by
  obtain ⟨-, h⟩ := h
  have had : sc.allowDirectives = false := by
    rw [L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h]
    split <;> simp_all
  obtain ⟨t, ht, hv⟩ := indicator_last h
  by_cases hi : sc.implicitValueLine = some sc.line
  · exact .inr hi
  · exact .inl ⟨⟨t, ht, by rcases hv with h | h | h <;> simp [h, hi]⟩, had⟩

/-- The `...` arm: `scanDocumentEnd` leaves only a comment on the marker's line. -/
lemma docEndArm {input : String} {sc p q : ScannerState} {c : Char} [L4YAML.Proofs.StreamContinuation.CanStep sc] (path : ScanPrefix input sc)
    (hd : scanDocumentEnd q = .ok sc) (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hb : OpenLanding c) (hl : p.line = sc.line) (hc : sc.col ≠ 0) : False := by
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨sp', hws, hh⟩ := sameLineWhites input sc p c sp inferInstance path hcorr hp hl hc
  exact L4YAML.Proofs.LineOpenGuard.LineTailSuffix.no_content_across_whites
    ((L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_restTailSuffix hcorr.end_eq hd).to_surface hcorr) hws hh (by rcases hb with rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl <;> decide) (by rcases hb with rfl | rfl <;> decide)

/-- A directive's scan parks at a non-nb character or at the end of input. -/
lemma directive_end {s s' : ScannerState} (hok : scanDirective s = .ok s') :
    s'.peek? = none ∨ ∃ c, s'.peek? = some c ∧ L4YAML.CharPredicates.isNbCharBool c = false := by
  unfold scanDirective at hok
  split at hok
  · cases hok
  · simp only at hok
    repeat' split at hok
    all_goals first
      | (cases hok; done)
      | (cases hok; exact L4YAML.Proofs.StructureProduction.skipToEndOfLine_outside_nb _)

/-- The `%` arm: no landing on the directive's line. -/
lemma directiveArm {input : String} {sc p q : ScannerState} {c : Char} [L4YAML.Proofs.StreamContinuation.CanStep sc] (path : ScanPrefix input sc)
    (hd : scanDirective q = .ok sc) (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hb : OpenLanding c) (hl : p.line = sc.line) (hc : sc.col ≠ 0) : False := by
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨sp', hws, hh⟩ := sameLineWhites input sc p c sp inferInstance path hcorr hp hl hc
  have hpk := directive_end hd
  rw [L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcorr] at hpk
  cases hws with
  | nil => rw [hh] at hpk; rcases hb with rfl | rfl <;> simp at hpk <;> revert hpk <;> decide
  | cons _ m _ hw _ => cases hw <;> simp at hpk <;> revert hpk <;> decide

/-- `ParkTokenArms`, PROVED: one arm per step kind. -/
lemma parkTokenArms (input : String) : ParkTokenArms input := by
  intro s sc p c can path hs hne h0 hp hb hl ha hc
  obtain ⟨q, d, -, hk | hk | hk | hk | hk⟩ := step_kind hs
  · exact (directiveArm (path.step hs) hk.2.2.2 hp hb hl hc).elim
  · rcases hk with ⟨-, rfl⟩ | ⟨-, hk⟩
    · exact (hne q rfl).elim
    · exact (docEndArm (path.step hs) hk hp hb hl hc).elim
  · rw [flow_flag hk.2 h0] at ha; cases ha
  · exact (indicatorArm hk.2).elim .inl (fun h => .inr (.inl h))
  · exact (contentArm path hs hk.2.2.2.2 hp hb hl ha hc).elim

/-- `ParkToken` and the off-level half of `ParkLineReads`, PROVED on the test tree (not a payment:
`ParkLineAt` is open and no census leaf moves). -/
lemma parkLineOff (input : String) : ParkLineOff input :=
  parkLineOff_of_token (parkToken_of_arms (parkTokenArms input))

/-! ### The sample (item 990) -/

/-- A base landing stands at or right of the top level. -/
lemma landing_floor {input : String} {sc p : ScannerState} {c : Char} (path : ScanPrefix input sc)
    (h0 : sc.flowLevel = 0) (hp : scanNextToken_preprocess sc = .ok (some (p, c))) :
    p.currentIndent ≤ (p.col : Int) := by
  have B := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have hR := L4YAML.Proofs.IndentReplay.repInv_of_prefix path
  have hfl := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp
  exact (L4YAML.Proofs.ColFloor.preprocess_colfloor hp B.cf B.base).floor
    ((L4YAML.Proofs.IndentReplay.RepInv_preprocess sc p c hp (dirInv_of_prefix path).2 hR.2 hR.1).2.2
      (by simp [ScannerState.inFlow, hfl, h0]))

/-- The at-or-left side, PROVED empty: at or left of the top level and at or right of it is at it,
where `landing_free` finds no level. -/
lemma leftReads (input : String) : LeftReads input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨hle, hoff⟩, _⟩, _⟩ hP _
  exfalso
  have hfree := landing_free path h0 hp hoff hP.1 hP.2.2
  have hfl := landing_floor path h0 hp
  unfold ScannerState.currentIndent at hle hfl
  cases hb : p.indents.back? with
  | none => rw [hb] at hle; simp at hle; omega
  | some e =>
    rw [hb] at hle hfl
    have hm : e ∈ p.indents := Array.mem_of_back? hb
    have : (p.indents.any fun e => e.column == (p.col : Int)) = true :=
      Array.any_eq_true'.mpr ⟨e, hm, by simp at hle hfl ⊢; omega⟩
    rw [hfree] at this; cases this

/-- `ParkLineAt`, PROVED: behind `-`, `?` or an explicit `:` the top level is left of the cursor
(`AtIndent`, `Behind`), so a landing on that line is at no level's column. -/
lemma parkLineAt (input : String) : ParkLineAt input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨⟨a, b, h₁, h₂, hws, hc⟩, hat⟩, _⟩, s1, hs1, h1⟩ hP hkl
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have hl := line_of_whites h₁ h₂ hin hws
  rcases parkToken_of_arms (parkTokenArms input) sc0 p c ⟨_, hs1⟩ path h0 hp ((open_step_bracket hs1 h0 h1).2 p c hp) hl hP.1
    (by rw [← h₁.col_eq]; exact hc) with ⟨⟨t, hbk, ht⟩, -⟩ | hv | hd
  · exfalso
    have B := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
    have hbi : L4YAML.Proofs.StepFacts.blockInd t.val = true := by
      rcases ht with h | h | ⟨h, -⟩ <;> rw [h] <;> rfl
    have hwd : L4YAML.Proofs.StepFacts.indicator t.val = some 1 := by
      rcases ht with h | h | ⟨h, -⟩ <;> rw [h] <;> rfl
    obtain ⟨-, hti, -⟩ := L4YAML.Proofs.StepFacts.atIndent_of_prefix path h0 t hbk hbi
    obtain ⟨-, -, hcol⟩ := (L4YAML.Proofs.StepFacts.behind_of_prefix path).1 t hbk 1 hwd
    have hge := L4YAML.Proofs.Serialization.TraceOf.ContentTransports.preprocess_col_ge_of_line_eq hp hl
    have hci := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le hp B.mono B.base
    have hw : ∀ l ks, levelsOf p = l :: ks → (l.width : Int) = p.currentIndent := fun l ks h =>
      levelsOf_head_width (L4YAML.Proofs.IndentStackBase.preprocess_base hp B.base)
        (L4YAML.Proofs.IndentStackMono.preprocess_mono hp B.mono) h
    apply hat
    refine ⟨fun ⟨ks, h⟩ => ?_, fun ⟨ks, h⟩ => ?_⟩ <;> (have := hw _ _ h; simp at this; omega)
  · have hv' : p.implicitValueLine = some p.line := by
      rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine sc0 p c hp, hl]; exact hv
    exact absurd ⟨hv', hP.1⟩ hP.2.1
  · left
    unfold ScannerState.markerOnLine
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine sc0 p c hp, hl, hd]; simp

/-- The white side, PROVED on the test tree. -/
lemma whiteReads (input : String) : WhiteReads input :=
  whiteReads_of_parkLine (parkLine_of_split (parkLineOff input) (parkLineAt input))

/-- A base state of a scan at column 0 with
`allowDirectives = false` is behind a node, past the input's start. -/
def StartNode (input : String) : Prop :=
  ∀ sc, ScanPrefix input sc → sc.flowLevel = 0 → sc.col = 0 → sc.allowDirectives = false →
    NodeLast sc ∧ 0 < sc.offset

/-- The line-start side off `StartNode`: behind a node it is the finished side's refusal. -/
lemma startReads_of_node {input : String} (hN : StartNode input) : StartReads input := by
  intro p ⟨sc0, c, path, h0, hp, ⟨⟨⟨sp, hcorr, hc0, had⟩, hoff⟩, _⟩, s1, hs1, h1⟩ hP hkl
  obtain ⟨hn, ho⟩ := hN sc0 path h0 (by rw [← hcorr.col_eq]; exact hc0) had
  exact (nodeBare input sc0 p c path h0 hp ((open_step_bracket hs1 h0 h1).2 p c hp) hn ho hoff hP hkl
    (openChecks input sc0 p c s1 path h0 hp hs1 h1).2).elim

/-- `StartNode`, PROVED, one arm per step kind: only a block scalar parks at column 0 with
`allowDirectives = false`. -/
lemma startNode (input : String) : StartNode input := by
  intro sc path h0 hc had
  cases path with
  | seed =>
    have : (StreamBridge.scanSeed input).allowDirectives = true := by
      delta StreamBridge.scanSeed; split
      · exact (L4YAML.Proofs.ScannerAllowDirectives.advance_preserves_allowDirectives _).trans rfl
      · rfl
    rw [this] at had; cases had
  | step hprev hs =>
    have hoff : 0 < sc.offset :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress _ sc hs)
    obtain ⟨q, d, hq, hk | hk | hk | hk | hk⟩ := step_kind hs
    · rw [(L4YAML.Proofs.DirectiveRuns.scanDirective_fields q sc hk.2.2.2).2.2,
        L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hk.2.2.2] at had; cases had
    · rcases hk with ⟨-, rfl⟩ | ⟨-, hk⟩
      · obtain ⟨ends, ds, htk, -, hds⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens q
        have := (L4YAML.Proofs.StepFacts.offset_behind_indicator (hprev.step hs) htk
          (wd := 3) (by rw [hds]; rfl)).2.2
        omega
      · rw [L4YAML.Proofs.ColFloor.scanDocumentEnd_shape hk] at had; simp at had
    · have hpk' := (adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)
      have hk2 := hk.2
      unfold scanNextToken_dispatchFlowIndicators at hk2
      simp only [bind, Except.bind, pure, Except.pure] at hk2
      repeat' split at hk2
      all_goals first
        | (cases hk2; done)
        | (simp only [Except.ok.injEq, Option.some.injEq] at hk2; subst hk2
           first
            | (exfalso; revert h0; simp [scanFlowSequenceStart, scanFlowMappingStart]; done)
            | (have := (L4YAML.Proofs.StaleCursorFloor.scanFlowSequenceEnd_cursor (s := adOf q)
                (by rw [hpk']; simp_all)).2; omega)
            | (have := (L4YAML.Proofs.StaleCursorFloor.scanFlowMappingEnd_cursor (s := adOf q)
                (by rw [hpk']; simp_all)).2; omega))
        | (rename_i hq' _ v hv; simp only [Except.ok.injEq, Option.some.injEq] at hk2; subst hk2
           have := L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hv
           simp at hq'; omega)
    · have := L4YAML.Proofs.LineOpenGuard.dispatchBlockIndicators_col_pos
        ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hk.2.2
      omega
    · obtain ⟨-, hnd, hd⟩ := hk.2.2
      change (adOf q).col = 0 → atDocumentBoundary (adOf q) = false at hnd
      change scanNextToken_dispatchContent (adOf q) d = .ok sc at hd
      have hpk' := (adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)
      have hfl := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hd
      by_cases hpr : d = '&' ∨ d = '!'
      · have := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hpr hpk' hd; omega
      · rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_col_pos_or_armed
          (by simp [ScannerState.inFlow]; omega) (fun h => hpr (.inl h)) (fun h => hpr (.inr h)) hpk' hnd hd
          with ⟨hbs, -⟩ | h
        · obtain ⟨str, sty, htk⟩ := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.dispatchContent_blockScalar_tokens
            hd (fun h => hpr (.inl h)) (by rcases hbs with rfl | rfl <;> decide) (fun h => hpr (.inr h)) hbs
          exact ⟨⟨_, by rw [htk]; exact Array.back?_push, .inl rfl⟩, hoff⟩
        · omega

/-- The line-start side, PROVED on the test tree. -/
lemma startReads (input : String) : StartReads input := startReads_of_node (startNode input)

/-- **`SavedOnLine`, PROVED on the test tree** off its consumer and four producers.  Not a payment:
`closeKeyRest` still asks `UnsavedOnLine`, and nothing here is in the library. -/
lemma savedOnLine (input : String) : SavedOnLine input :=
  savedOnLine_of_reads (colonRefused input) (whiteReads input) (finishedReads input) (startReads input)
    (leftReads input)

/-! ### `closeKeyRest` by build (item 990's skeleton; outside the sample's lines) -/

/-- **`closeKeyRest` by build**: `SideCloseKeyRest` off `CloseLine`, `SavedOnLine` and a third
hypothesis, `UnsavedOnLine` (the opens that did not save their key).  Route compiles; not a payment. -/
lemma closeKeyRest_of {input : String} (C : CloseLine input) (S : SavedOnLine input)
    (U : UnsavedOnLine input) : SideCloseKeyRest input :=
  sides_of_goals C (savedOff_of_line S) (unsavedOff_of_line U)

/-- With `CloseLine` (item 960) and `SavedOnLine` proved on the test tree, one hypothesis is left. -/
lemma closeKeyRest_of_unsaved {input : String} (U : UnsavedOnLine input) : SideCloseKeyRest input :=
  closeKeyRest_of (closeLine input) (savedOnLine input) U

end Tests.AdversarialInstantiation.SavedOnLineRows
