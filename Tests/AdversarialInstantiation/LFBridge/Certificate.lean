module

public import Tests.AdversarialInstantiation.LFBridge.Span
public import Tests.AdversarialInstantiation
public import L4YAML.Proofs.Scanner.ScalarWalkColFloor

@[expose] public section Blanket

set_option autoImplicit false

/-!
# The scanner side of item 746

`bridge3B_excludes` completes the LF-only dash/plain/tab refusal certificate
using source byte spans and the line/tail constructors already in P746.
-/

namespace Tests.AdversarialInstantiation
namespace P744
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.PreprocessProduction

open L4YAML.SpanBridge

/-- The two text obligations, checked directly against UTF-8 scanner offsets.
A different first character or a multiline body does not satisfy this predicate. -/
def byteTextB (s1 p s2 : ScannerState) (c : Char) : Bool :=
  (textBetween s1.input s1.offset p.offset).all (· == ' ') &&
  match textBetween p.input p.offset s2.offset with
  | [] => false
  | d :: w => d == c && w.all okC

lemma step_entry_info {sc s s1 : ScannerState}
    (hq : scanNextToken_preprocess sc = .ok (some (s, '-')))
    (hc : isBlockEntryCandidate s = true) (hf : s.inFlow = false)
    (hfloor : s.currentIndent ≤ (s.col : Int)) (h : scanNextToken sc = .ok (some s1)) : s1.inFlow = false ∧ s1.currentIndent = (s.col : Int) ∧ s1.col = s.col + 1 := by
  have hpk : s.peek? = some '-' := L4YAML.Proofs.StreamAccum.preprocess_some_peek hq
  have hS : scanNextToken_dispatchStructural s '-' = .ok none := by
    have h1 : atDocumentStart s = false := by
      cases hd : atDocumentStart s
      · rfl
      · obtain ⟨-, -, h1, -⟩ := atDocumentStart_decompose hd
        simp only [isBlockEntryCandidate, h1] at hc
        exact absurd hc (by decide)
    have h2 : atDocumentEnd s = false := by
      cases hd : atDocumentEnd s
      · rfl
      · obtain ⟨-, h0, -, -⟩ := atDocumentEnd_decompose hd
        rw [show s.peekAt? 0 = s.peek? from rfl, hpk] at h0; cases h0
    simp [scanNextToken_dispatchStructural, hf, h1, h2, pure, Except.pure]
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure, hq, hS] at h
  generalize hs2 : (if s.allowDirectives = true then
    { s with allowDirectives := false, documentEverStarted := true } else s) = s2 at h
  have h2 : s2.inFlow = false ∧ isBlockEntryCandidate s2 = true := by
    split at hs2 <;> subst hs2
    · exact ⟨hf, hc⟩
    · exact ⟨hf, hc⟩
  obtain ⟨hf2, hc2⟩ := h2
  have hF : ∀ x, scanNextToken_dispatchFlowIndicators s2 '-' = .ok (some x) → False := by
    intro x hx
    unfold scanNextToken_dispatchFlowIndicators at hx
    simp only [bind, Except.bind, pure, Except.pure] at hx
    split at hx
    · cases hx
    · simp only [show ('-' == '[') = false by decide, show ('-' == ']') = false by decide,
        show ('-' == '{') = false by decide, show ('-' == '}') = false by decide,
        show ('-' == ',') = false by decide, Bool.false_eq_true, ↓reduceIte] at hx
      cases hx
  have hB0 : scanNextToken_dispatchBlockIndicators s2 '-' = .ok none → False := by
    intro hx
    unfold scanNextToken_dispatchBlockIndicators at hx
    simp only [bind, Except.bind, pure, Except.pure, hf2, hc2] at hx
    simp only [show ('-' == '-' && !false && true) = true by decide, ↓reduceIte] at hx
    split at hx <;> cases hx
  have hB1 : ∀ x, scanNextToken_dispatchBlockIndicators s2 '-' = .ok (some x) →
      x.inFlow = false ∧ x.currentIndent = (s.col : Int) ∧ x.col = s.col + 1 := by
    intro x hx
    have := L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hx
    simp only [ScannerState.inFlow, this] at hf2 ⊢
    refine ⟨hf2, ?_⟩
    obtain ⟨hnf, hok⟩ := L4YAML.Proofs.PreprocessIndentStable.dispatchBlockIndicators_dash_scan hx
    have hci : s2.currentIndent = s.currentIndent := by split at hs2 <;> subst hs2 <;> rfl
    have hcol : s2.col = s.col := by split at hs2 <;> subst hs2 <;> rfl
    have hpk2 : s2.peek? = some '-' := by split at hs2 <;> subst hs2 <;> exact hpk
    have hcc := (L4YAML.Proofs.StaleCursorFloor.scanBlockEntry_line_col hnf hpk2 hok).2
    have hu := L4YAML.Proofs.IndentStackCover.scanBlockEntry_top_le hnf hok
      (by rwa [hci, hcol])
    have hl := L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_col_le_currentIndent hnf hok
    exact ⟨by omega, by omega⟩
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact (hF _ ‹_›).elim
    | exact (hB0 ‹_›).elim
    | (cases h; exact hB1 _ ‹_›)

lemma step_word_info {sc s s2 : ScannerState} {c : Char} {sp : SurfPos}
    (hq : scanNextToken_preprocess sc = .ok (some (s, c))) (hc : c.isAlphanum = true)
    (hf : s.inFlow = false) (hcorr : ScannerSurfCorr s sp)
    (h : scanNextToken sc = .ok (some s2)) :
    ∃ g sp', SNsPlain 0 .blockIn sp g ∧ GStar SSWhite g sp' ∧ (g = sp' → s2.peek? ≠ some '#') ∧ ScannerSurfCorr s2 sp' ∧
      s2.indents = s.indents ∧ (s2.line = s.line → s.col ≤ s2.col) := by
  have hpk : s.peek? = some c := L4YAML.Proofs.StreamAccum.preprocess_some_peek hq
  have hne : ∀ d : Char, d.isAlphanum = false → c ≠ d := by
    rintro d hd rfl; rw [hc] at hd; cases hd
  have hp0 : s.peekAt? 0 = some c := by
    obtain ⟨cs, col⟩ := sp
    cases cs with
    | nil => have := peek_eq_head_of_corr hcorr; rw [hpk] at this; cases this
    | cons a r =>
      have := peek_eq_head_of_corr hcorr; rw [hpk] at this
      simp only [List.head?_cons, Option.some.injEq] at this; subst this
      exact peekAt_zero_corr s _ hcorr _ r rfl
  have h1 : atDocumentStart s = false := by
    cases hd : atDocumentStart s
    · rfl
    · obtain ⟨-, h0, -, -⟩ := atDocumentStart_decompose hd
      rw [hp0] at h0; exact absurd (Option.some.inj h0) (hne _ (by decide))
  have h2 : atDocumentEnd s = false := by
    cases hd : atDocumentEnd s
    · rfl
    · obtain ⟨-, h0, -, -⟩ := atDocumentEnd_decompose hd
      rw [hp0] at h0; exact absurd (Option.some.inj h0) (hne _ (by decide))
  have hS : scanNextToken_dispatchStructural s c = .ok none := by
    simp [scanNextToken_dispatchStructural, hf, h1, h2, pure, Except.pure, hne '%' (by decide)]
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure, hq, hS] at h
  generalize hs2 : (if s.allowDirectives = true then
    { s with allowDirectives := false, documentEverStarted := true } else s) = s2' at h
  have hF : ∀ x, scanNextToken_dispatchFlowIndicators s2' c = .ok (some x) → False := by
    intro x hx
    unfold scanNextToken_dispatchFlowIndicators at hx
    simp only [bind, Except.bind, pure, Except.pure] at hx
    split at hx
    · cases hx
    · simp only [beq_eq_false_iff_ne.mpr (hne '[' (by decide)),
        beq_eq_false_iff_ne.mpr (hne ']' (by decide)), beq_eq_false_iff_ne.mpr (hne '{' (by decide)),
        beq_eq_false_iff_ne.mpr (hne '}' (by decide)), beq_eq_false_iff_ne.mpr (hne ',' (by decide)),
        Bool.false_eq_true, ↓reduceIte] at hx
      cases hx
  have hB : ∀ x, scanNextToken_dispatchBlockIndicators s2' c = .ok (some x) → False := by
    intro x hx
    unfold scanNextToken_dispatchBlockIndicators at hx
    simp only [pure, Except.pure, beq_eq_false_iff_ne.mpr (hne '-' (by decide)),
      beq_eq_false_iff_ne.mpr (hne '?' (by decide)), beq_eq_false_iff_ne.mpr (hne ':' (by decide)),
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hx
    cases hx
  have h2' : s2'.inFlow = false ∧ s2'.peek? = some c ∧ atDocumentBoundary s2' = false ∧
      ScannerSurfCorr s2' sp := by
    have hb : atDocumentBoundary s = false := by simp [atDocumentBoundary, h1, h2]
    split at hs2 <;> subst hs2
    · exact ⟨hf, hpk, hb, ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix,
        hcorr.indent_cols_nonneg, hcorr.line_col⟩⟩
    · exact ⟨hf, hpk, hb, hcorr⟩
  obtain ⟨hf2, hpk2, hb2, hcorr2⟩ := h2'
  have hC : ∀ x, scanNextToken_dispatchContent s2' c = .ok x →
      ∃ g sp', SNsPlain 0 .blockIn sp g ∧ GStar SSWhite g sp' ∧ (g = sp' → x.peek? ≠ some '#') ∧ ScannerSurfCorr x sp' ∧
      x.indents = s.indents ∧ (x.line = s.line → s.col ≤ x.col) := by
    intro x hx
    unfold scanNextToken_dispatchContent at hx
    simp only [beq_eq_false_iff_ne.mpr (hne '&' (by decide)),
      beq_eq_false_iff_ne.mpr (hne '*' (by decide)), beq_eq_false_iff_ne.mpr (hne '!' (by decide)),
      beq_eq_false_iff_ne.mpr (hne '|' (by decide)), beq_eq_false_iff_ne.mpr (hne '>' (by decide)),
      beq_eq_false_iff_ne.mpr (hne '"' (by decide)), beq_eq_false_iff_ne.mpr (hne '\'' (by decide)),
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, hf2] at hx
    split at hx
    · rename_i hst
      obtain ⟨g, sp', a1, a2, a4, a3⟩ :=
        L4YAML.Proofs.ScalarProduction.scanPlainScalar_prod s2' sp hcorr2 hpk2 hst hf2
          (fun _ => hb2) hx
      have hi : s2'.indents = s.indents := by split at hs2 <;> subst hs2 <;> rfl
      have hl : s2'.line = s.line := by split at hs2 <;> subst hs2 <;> rfl
      have hc' : s2'.col = s.col := by split at hs2 <;> subst hs2 <;> rfl
      exact ⟨g, sp', a1, a2, a4, a3,
        (L4YAML.Proofs.FlowIndentStable.scanPlainScalar_preserves_indents hx).trans hi,
        fun h => by rw [← hc']; exact L4YAML.Proofs.ScalarWalkColFloor.scanPlainScalar_sameline_col_ge hf2 hx (h.trans hl.symm)⟩
    · cases hx
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact (hF _ ‹_›).elim
    | exact (hB _ ‹_›).elim
    | (cases h; exact hC _ ‹_›)



lemma lineBreaks_noBreak (pre mid : List Char)
    (h : ∀ c ∈ mid, ¬ isLineBreakProp c) : lineBreaks (pre ++ mid) = lineBreaks pre := by
  induction mid using chars_snoc_induction with
  | h0 => simp
  | hs l c ih =>
    have hw : c ≠ '\r' ∧ c ≠ '\n' := by
      exact ⟨fun he => h c (by simp) (by rw [he]; decide),
        fun he => h c (by simp) (by rw [he]; decide)⟩
    rw [← List.append_assoc, lineBreaks_snoc, ih (fun d hd => h d (by simp [hd]))]
    simp [hw.1, hw.2]

lemma sameLine_of_span {a b : ScannerState} {x y : SurfPos}
    (ha : ScannerSurfCorr a x) (hb : ScannerSurfCorr b y)
    (hin : a.input = b.input) {mid : List Char}
    (hspan : x.chars = mid ++ y.chars) (h : ∀ c ∈ mid, ¬ isLineBreakProp c) :
    b.line = a.line := by
  obtain ⟨p, hp, _⟩ := ha.input_prefix
  have hq : b.input.toList = (p ++ mid) ++ y.chars := by rw [← hin, hp, hspan, List.append_assoc]
  rw [(hb.line_col _ hq).2.2.2.1, (ha.line_col _ hp).2.2.2.1, lineBreaks_noBreak p mid h]

open L4YAML.Proofs.ColFloor (Forward)
open L4YAML.Proofs.EntryBoundaryLayout (preprocess_save_elim)
open L4YAML.Proofs.PreprocessIndentStable (saveSimpleKey_col unwindIndents_col)
open L4YAML.Proofs.ScannerCorrectness (unwindIndents_preserves_line)
open L4YAML.Proofs.PropsRunLineCoupling (saveSimpleKey_line)
open L4YAML.Proofs.CloseStaleExplicitKey

lemma prep_forward {a b : ScannerState} {c : Char}
    (h : scanNextToken_preprocess a = .ok (some (b, c))) : Forward a b := by
  obtain ⟨u, s, hskip, rfl, hu⟩ := preprocess_save_elim h
  refine (L4YAML.Proofs.ColFloor.skipToContent_forward hskip).trans (Forward.of_fields ?_ ?_)
  · rw [closeStaleExplicitKey_line, saveSimpleKey_line]
    rcases hu with rfl | rfl
    · rfl
    · exact unwindIndents_preserves_line _ _
  · rw [closeStaleExplicitKey_col, saveSimpleKey_col]
    rcases hu with rfl | rfl
    · rfl
    · exact unwindIndents_col _ _

open L4YAML.Proofs.StreamAccum (preprocess_landing_at_level)
open L4YAML.Proofs.IndentStackMono (Mono)

lemma prep_preserves_indent_above {a b : ScannerState} {c : Char}
    (h : scanNextToken_preprocess a = .ok (some (b, c)))
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase a) (mono : Mono a)
    (hcol : a.currentIndent < (b.col : Int)) : b.indents = a.indents := by
  by_cases he : b.indents = a.indents
  · exact he
  · exfalso
    obtain ⟨e, _, hm, hce⟩ := preprocess_landing_at_level h he base
    have hle := mono.le_currentIndent e hm
    omega


lemma alpha_no_break {c : Char} (h : c.isAlphanum = true) : ¬ isLineBreakProp c := by
  intro hc
  rcases hc with hf | hr
  · have : c = '\n' := by simpa [isLineFeedProp] using hf
    subst c; contradiction
  · have : c = '\r' := by simpa [isCarriageReturnProp] using hr
    subst c; contradiction

lemma text_no_break {W : List Char} (h : Text W) : ∀ c ∈ W, ¬ isLineBreakProp c := by
  intro c hc
  rcases h c hc with ha | rfl | rfl
  · exact alpha_no_break ha
  · decide
  · decide

lemma trailingWhitesNonempty {g z : SurfPos} (hw : GStar SSWhite g z) (hne : g ≠ z) :
    ∃ pre d, g.chars = pre ++ d :: z.chars ∧ (d = ' ' ∨ d = '\t') := by
  obtain ⟨X, hx, hw', hcol⟩ := P716.whites_chars hw
  rcases List.eq_nil_or_concat X with he | ⟨pre, d, he⟩
  · have hz : z.col = g.col := by simpa [he] using hcol
    have hchars : g.chars = z.chars := by simpa [he] using hx
    exact (hne (by cases g; cases z; simp_all)).elim
  · simp only [List.concat_eq_append] at he
    exact ⟨pre, d, by rw [hx, he, List.append_assoc]; rfl, hw' d (by simp [he])⟩

lemma separation_of_plain_stop {y g z : SurfPos} {s2 : ScannerState} {c : Char} {W : List Char}
    (hc : c.isAlphanum = true) (hW : y.chars = c :: (W ++ z.chars))
    (hs : SNsPlain 0 .blockIn y g) (hw : GStar SSWhite g z)
    (hz : ScannerSurfCorr s2 z) (hhash : g = z → s2.peek? ≠ some '#')
    {Wh Cm R : List Char} (hZ : z.chars = Wh ++ Cm ++ '\n' :: R)
    (hww : P716.White Wh) (hhead : Cm.head? = some '#') :
    ∃ pre d, W ++ Wh = pre ++ [d] ∧ (d = ' ' ∨ d = '\t') := by
  rcases List.eq_nil_or_concat Wh with he | ⟨pre, d, he⟩
  · subst Wh
    have hhz : z.chars.head? = some '#' := by rw [hZ]; cases Cm <;> simp_all
    have hn : g ≠ z := fun h => hhash h (by rwa [peek_eq_head_of_corr hz])
    obtain ⟨T, d, ht, hd⟩ := trailingWhitesNonempty hw hn
    obtain ⟨R, hr⟩ := snsPlain_suffix hs
    have he : c :: W = (R ++ T) ++ [d] := by
      apply List.append_cancel_right (bs := z.chars)
      calc
        (c :: W) ++ z.chars = y.chars := hW.symm
        _ = R ++ g.chars := hr.symm
        _ = R ++ T ++ [d] ++ z.chars := by simp [ht, List.append_assoc]
    cases hp : R ++ T with
    | nil =>
      rw [hp] at he
      have eq : c = d := (List.cons.inj he).1
      subst d
      rcases hd with rfl | rfl <;> contradiction
    | cons head pre =>
      rw [hp] at he
      exact ⟨pre, d, by simpa using (List.cons.inj he).2, hd⟩
  · simp only [List.concat_eq_append] at he
    exact ⟨W ++ pre, d, by rw [he, List.append_assoc], hww d (by simp [he])⟩

/-- A comment must have a separating white character in the word's tail.
An unseparated comment is not silently accepted as a grammar line. -/
lemma line_of_split {G X C : List Char} (hx : Text X)
    (hh : C = [] ∨ C.head? = some '#')
    (hc : ∀ d ∈ C, isLineBreakBool d = false)
    (hsep : C ≠ [] → ∃ pre d, X = pre ++ [d] ∧ (d = ' ' ∨ d = '\t')) :
    P734.Line G (X ++ C ++ '\n' :: G) := by
  by_cases he : C = []
  · subst C
    simpa only [List.append_nil] using (P746.text_line hx (P734.Line.nl (G := G)))
  · obtain ⟨pre, d, hX, hd⟩ := hsep he
    have hpre : Text pre := fun v hv => hx v (by rw [hX]; exact List.mem_append_left _ hv)
    cases C with
    | nil => contradiction
    | cons mark body =>
      have hm : mark = '#' := by simpa using hh.resolve_left (by simp)
      subst mark
      have hb : ∀ v ∈ body, isLineBreakBool v = false :=
        fun v hv => hc v (List.mem_cons_of_mem _ hv)
      rw [hX]
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
        (P746.text_line hpre (P734.Line.cm (G := G) body hd hb))

lemma twoWithLandingFacts {input : String} {s s1 p s2 : ScannerState} {c : Char}
    (hq : scanNextToken_preprocess (P711.seed input) = .ok (some (s, '-')))
    (hc : isBlockEntryCandidate s = true)
    (h : scanNextToken (P711.seed input) = .ok (some s1))
    (hq1 : scanNextToken_preprocess s1 = .ok (some (p, c))) (hal : c.isAlphanum = true)
    (h2 : scanNextToken s1 = .ok (some s2))
    (hAbytes : ∃ k, L4YAML.SpanBridge.textBetween s1.input s1.offset p.offset =
      List.replicate k ' ')
    (hBbytes : ∃ W, L4YAML.SpanBridge.textBetween p.input p.offset s2.offset = c :: W ∧ Text W) :
    ∃ sp a W z, SLDocumentPrefix ⟨input.toList, 0⟩ sp ∧ sp.col = 0 ∧ P724.Dash (skipSep sp) ∧
      (skipSep sp).chars = '-' :: (List.replicate (a + 1) ' ' ++ c :: (W ++ z.chars)) ∧
      Text W ∧ ScannerSurfCorr s2 z ∧ s2.currentIndent = ((skipSep sp).col : Int) ∧
      (skipSep sp).col < z.col ∧ ('\r' ∉ input.toList → '\r' ∉ z.chars) ∧
      (∀ Wh Cm R : List Char, z.chars = Wh ++ Cm ++ '\n' :: R →
        P716.White Wh → Cm.head? = some '#' →
        ∃ pre d, W ++ Wh = pre ++ [d] ∧ (d = ' ' ∨ d = '\t')) := by
  obtain ⟨sp, rest, hpre, hcol, hch, hd, hc1⟩ := P740.entry hq hc h
  have hbl : ∀ d, rest.head? = some d → isBlankBool d = true := by
    obtain ⟨r, hr, hb⟩ := hd
    rw [hch] at hr; cases hr; exact hb
  have hseed :
      (P711.seed input).indents = (ScannerState.mk' input).indents := by
    unfold P711.seed
    dsimp only
    split
    · rw [L4YAML.Proofs.DirectiveRuns.consumeBOM_indents]
      rfl
    · rfl
  have hbase : L4YAML.Proofs.IndentStackBase.SentinelBase (P711.seed input) := by
    unfold L4YAML.Proofs.IndentStackBase.SentinelBase
    rw [hseed]
    rfl
  have hmono := (L4YAML.Proofs.IndentStackMono.mk'_mono input).of_indents_eq hseed
  have hsize : (P711.seed input).indents.size ≤ 1 := by rw [hseed]; exact Nat.le_refl 1
  have hci : s.currentIndent = -1 := by
    rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq
      (L4YAML.Proofs.StreamAccum.preprocess_indents_of_size_le_one hsize hq)]
    exact hbase.currentIndent_of_size_le_one hsize
  have hfl : s.inFlow = false := by
    have h1 := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hq
    have h2 : (P711.seed input).flowLevel = 0 := by
      simp only [P711.seed]
      split
      · rw [consumeBOM_flowLevel]; rfl
      · rfl
    simp [ScannerState.inFlow, h1, h2]
  obtain ⟨hf1, hci1, hcol1⟩ := step_entry_info hq hc hfl (by omega) h
  have hpFlow : p.inFlow = false := by
    have h := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hq1
    simpa [ScannerState.inFlow, h] using hf1
  have hh : (⟨rest, (skipSep sp).col + 1⟩ : SurfPos).chars.head? ≠ some '#' := by
    intro h0
    exact absurd (hbl _ h0) (by decide)
  obtain ⟨y, hy, _⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_separate_at_anyCol 0 s1
      ⟨rest, (skipSep sp).col + 1⟩ p c hc1 hq1 (GStar.nil _)
      (fun _ _ hx => hh (by rw [← peek_eq_head_of_corr hc1]; exact hx.2))
  obtain ⟨g, z, hplain, hwhite, hhash, hz, hid, hC⟩ := step_word_info hq1 hal hpFlow hy h2
  have hpIn : p.input = s1.input := L4YAML.Proofs.TabIndentBridge.preprocess_input hq1
  have hzIn : s2.input = s1.input :=
    L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanNextToken_input hc1 h2
  have hpzIn : p.input = s2.input := hpIn.trans hzIn.symm
  have hsz : z.chars <:+ y.chars :=
    (gstar_suffix (fun _ _ h => sswhite_suffix h) hwhite).trans (snsPlain_suffix hplain)
  have hpa := L4YAML.SpanBridge.offset_le_of_suffix hy hz hpzIn hsz
  have hsA := L4YAML.SpanBridge.textBetween_corresponds hc1 hy hpIn.symm
    (L4YAML.Proofs.ScannerCorrectness.preprocess_offset_ge s1 p c hq1)
  have hsB := L4YAML.SpanBridge.textBetween_corresponds hy hz hpzIn hpa
  obtain ⟨k, hkBytes⟩ := hAbytes
  obtain ⟨W, hwBytes, hT⟩ := hBbytes
  have hk := hsA.trans (congrArg (fun m => m ++ y.chars) hkBytes)
  have hW : y.chars = c :: (W ++ z.chars) :=
    hsB.trans (congrArg (fun m => m ++ z.chars) hwBytes)
  have hs1p : p.line = s1.line := sameLine_of_span hc1 hy hpIn.symm hk
    (fun d hd => by have he := List.eq_of_mem_replicate hd; subst d; decide)
  have hps2 : s2.line = p.line := sameLine_of_span hy hz hpzIn hW
    (fun d hd => (List.mem_cons.mp hd).elim (fun he => by subst d; exact alpha_no_break hal)
      (text_no_break hT d))
  have hpreCol := (prep_forward hq1).col_le_of_line_eq hs1p
  have hscCol := hC hps2
  have hbase1 := L4YAML.Proofs.IndentStackBase.scanNextToken_base h hbase
  have hmono1 := L4YAML.Proofs.IndentStackMono.scanNextToken_mono h hmono hbase
  have hpi := prep_preserves_indent_above hq1 hbase1 hmono1 (by omega)
  have hci2 := L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq (hid.trans hpi)
  have hcols : (skipSep sp).col = s.col := by
    have e := hc1.col_eq
    change (skipSep sp).col + 1 = s1.col at e
    omega
  have hInput : s2.input = input := by
    obtain ⟨_, _, hcSeed, _, _⟩ := L4YAML.Proofs.StreamAccum.initial_stream_and_prefix input
    rw [hzIn, StreamBridge.scanNextToken_input hcSeed h]
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  have hNoCR : '\r' ∉ input.toList → '\r' ∉ z.chars := by
    intro hn hm
    obtain ⟨pre, hp, _⟩ := hz.input_prefix
    exact hn (by rw [← hInput, hp]; exact List.mem_append_right _ hm)
  have hsep (Wh Cm R : List Char) := @separation_of_plain_stop y g z s2 c W hal hW hplain hwhite hz hhash Wh Cm R
  cases k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at hk
    have hb := hbl c (by rw [hk, hW]; rfl)
    simp only [isBlankBool, isWhiteSpaceBool, isLineBreakBool, isSpaceBool, isTabBool,
      Bool.or_eq_true] at hb
    rcases hb with (hb | hb) | (hb | hb) <;> (have hb := beq_iff_eq.mp hb; subst hb; exact absurd hal (by decide))
  | succ a => exact ⟨sp, a, W, z, hpre, hcol, hd, by change rest = _ at hk; rw [hch, hk, hW], hT, hz, by omega, by have e := hz.col_eq; omega, hNoCR, hsep⟩


lemma threeFromLfByteCheck {input : String} {s s1 p s2 : ScannerState} {c : Char} {e : ScanError}
    (hq : scanNextToken_preprocess (P711.seed input) = .ok (some (s, '-')))
    (hc : isBlockEntryCandidate s = true)
    (h : scanNextToken (P711.seed input) = .ok (some s1))
    (hq1 : scanNextToken_preprocess s1 = .ok (some (p, c))) (hal : c.isAlphanum = true)
    (h2 : scanNextToken s1 = .ok (some s2)) (htext : byteTextB s1 p s2 c = true)
    (h3 : scanNextToken s2 = .error e) (hk : e.ctorIdx = 0) (hs : P711.siteOf s2 = .land)
    (hLF : '\r' ∉ input.toList) :
    P734.DashTab input := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp htext
  have hA : ∃ k, textBetween s1.input s1.offset p.offset = List.replicate k ' ' :=
    ⟨_, List.eq_replicate_of_mem fun d hd => beq_iff_eq.mp (List.all_eq_true.mp ha d hd)⟩
  have hB : ∃ W, textBetween p.input p.offset s2.offset = c :: W ∧ Text W := by
    cases he : textBetween p.input p.offset s2.offset with
    | nil => simp [he] at hb
    | cons d w =>
      simp only [he] at hb
      obtain ⟨hd, hw⟩ := Bool.and_eq_true_iff.mp hb
      refine ⟨w, by rw [beq_iff_eq.mp hd], ?_⟩
      intro v hv
      have hh := List.all_eq_true.mp hw v hv
      simp [okC, Bool.or_eq_true] at hh
      rcases hh with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
  obtain ⟨sp, a, W, z, hp, hcol, _, hr, htextW, hcorr, hi, hzcol, hCR, hsep⟩ :=
    twoWithLandingFacts hq hc h hq1 hal h2 hA hB
  obtain ⟨mid, hlines, ht⟩ := P728.land_of_refused hcorr h3 hk hs
  have hb : s2.currentIndent ≤ ((skipSep sp).col : Int) := by omega
  have hindent : 0 ≤ s2.currentIndent := by omega
  have hn := hCR hLF
  cases hlines with
  | nil =>
    obtain ⟨sx, _, _, hind, ht, _⟩ := ht
    have hge : z.col ≤ sx.col := by have := (P716.indent_chars hind).2; omega
    omega
  | cons _ m _ hlead htail =>
    obtain ⟨Wh, Cm, hsplit, hw, hhead, hcm, hm⟩ := P746.lineEnd_chars hlead hn
    have hn' : '\r' ∉ m.chars := fun hx => hn (by simp [hsplit, hx])
    obtain ⟨j, hj, hTail⟩ := P746.tail_of htail hm hn' ht hindent
    have hW : Text (W ++ Wh) := by
      intro d hd
      rcases List.mem_append.mp hd with hi | hi
      · exact htextW d hi
      · exact Or.inr (hw d hi)
    have hLine : P734.Line m.chars (W ++ z.chars) := by
      rw [hsplit]
      simpa only [List.append_assoc] using
        (line_of_split (G := m.chars) hW hhead hcm
          (fun he => hsep Wh Cm m.chars hsplit hw (hhead.resolve_left he)))
    exact ⟨sp, j, m.chars, hp, hcol, a, c, W ++ z.chars, hr, hal, hLine, by omega, hTail⟩

/-- An executable certificate for the LF-only dash/plain/tab case. This
recognizes a sufficient condition, not the complement of YAML's language. -/
def bridge3B (input : String) : Bool :=
  if input.toList.contains '\r' then false else
  let seed := P711.seed input
  match scanNextToken_preprocess seed, scanNextToken seed with
  | .ok (some (s, '-')), .ok (some s1) =>
    if !isBlockEntryCandidate s then false else
    match scanNextToken_preprocess s1, scanNextToken s1 with
    | .ok (some (p, c)), .ok (some s2) =>
      if !(c.isAlphanum && byteTextB s1 p s2 c) then false else
      match scanNextToken s2 with
      | .error e => e.ctorIdx == 0 && P711.siteOf s2 == .land
      | .ok _ => false
    | _, _ => false
  | _, _ => false

/-- All positive certificates, not just sampled inputs, have a grammar reading
at the dash and a barred tab landing. -/
lemma bridge3B_sound {input : String} (hb : bridge3B input = true) :
    P734.DashTab input := by
  unfold bridge3B at hb
  split at hb
  · contradiction
  · rename_i hLF
    dsimp only [] at hb
    split at hb
    · rename_i s s1 hq h
      split at hb
      · contradiction
      · rename_i hc
        split at hb
        · rename_i p c s2 hq1 h2
          split at hb
          · contradiction
          · rename_i htext
            split at hb
            · rename_i e h3
              obtain ⟨he, hs⟩ := Bool.and_eq_true_iff.mp hb
              have hc' : isBlockEntryCandidate s = true := by simpa using hc
              have hText : c.isAlphanum = true ∧ byteTextB s1 p s2 c = true := by simpa using htext
              exact threeFromLfByteCheck hq hc' h hq1 hText.1 h2 hText.2 h3
                (beq_iff_eq.mp he) (beq_iff_eq.mp hs) (by simpa using hLF)
            · contradiction
        · contradiction
    · contradiction

lemma bridge3B_excludes {input : String} (h : bridge3B input = true) :
    ¬ ExactSurfaceLanguage input := P734.outside (bridge3B_sound h)

#print axioms bridge3B_sound
#print axioms bridge3B_excludes

end P744
end Tests.AdversarialInstantiation

end Blanket
