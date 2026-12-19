module

public import Tests.AdversarialInstantiation.LFBridge.Span
public import Tests.AdversarialInstantiation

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
  obtain ⟨sp, rest, hp, hcol, hdash, hd, hc1⟩ := P740.entry hq hc h
  obtain ⟨_, _, hcSeed, _, _⟩ := L4YAML.Proofs.StreamAccum.initial_stream_and_prefix input
  have hSeedFlow : (P711.seed input).flowLevel = 0 := by
    simp only [P711.seed]
    split
    · rw [consumeBOM_flowLevel]; rfl
    · rfl
  have hsFlow : s.inFlow = false := by
    simp [ScannerState.inFlow, L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hq,
      hSeedFlow]
  have hs1Flow := P744.step_entry_flow hq hc hsFlow h
  have hpFlow : p.inFlow = false := by
    have hflow := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hq1
    simpa [ScannerState.inFlow, hflow] using hs1Flow
  obtain ⟨q, hqCorr⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hcSeed s _ hq
  have hqHead : q.chars.head? = some '-' := by
    rw [← peek_eq_head_of_corr hqCorr]
    exact L4YAML.Proofs.StreamAccum.preprocess_some_peek hq
  have hDashCol : (skipSep sp).col = s.col := by
    obtain ⟨qchars, qcol⟩ := q
    cases qchars with
    | nil => cases hqHead
    | cons v vs =>
      have hv : v = '-' := by simpa using hqHead
      subst v
      have he := hqCorr.col_eq
      change qcol = s.col at he
      subst qcol
      have hc' := (P740.step_entry hq hc hsFlow hqCorr h).col_eq
      have hs' := hc1.col_eq
      change s.col + 1 = s1.col at hc'
      change (skipSep sp).col + 1 = s1.col at hs'
      omega
  obtain ⟨y, hy⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hc1 p c hq1
  obtain ⟨z, hz⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr _ _ hc1 s2 h2
  have hpIn := L4YAML.Proofs.TabIndentBridge.preprocess_input hq1
  have hzIn := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanNextToken_input hc1 h2
  obtain ⟨k, hkBytes⟩ := hA
  obtain ⟨W, hWBytes, hT⟩ := hB
  have hGap := (L4YAML.SpanBridge.textBetween_corresponds hc1 hy hpIn.symm
    (L4YAML.Proofs.ScannerCorrectness.preprocess_offset_ge s1 p c hq1)).trans
      (congrArg (fun m => m ++ y.chars) hkBytes)
  have hOrdered : p.offset ≤ s2.offset := by
    by_cases horder : p.offset ≤ s2.offset
    · exact horder
    · exfalso
      have hempty : p.input.toUTF8.extract p.offset s2.offset = ByteArray.empty :=
        ByteArray.extract_eq_empty_iff.mpr (by omega)
      rw [L4YAML.SpanBridge.textBetween, hempty] at hWBytes
      change ([] : List Char) = c :: W at hWBytes
      cases hWBytes
  have hW : y.chars = c :: (W ++ z.chars) :=
    (L4YAML.SpanBridge.textBetween_corresponds hy hz (hpIn.trans hzIn.symm) hOrdered).trans
      (congrArg (fun m => m ++ z.chars) hWBytes)
  have hs1p : p.line = s1.line := sameLine_of_span hc1 hy hpIn.symm hGap
    (fun d hd => by have he := List.eq_of_mem_replicate hd; subst d; decide)
  have hPreCol := (prep_forward hq1).col_le_of_line_eq hs1p
  have hs1Col := hc1.col_eq
  change (skipSep sp).col + 1 = s1.col at hs1Col
  have hi := P748.indent hq hc h hq1 hal h2 (by omega)
  have hInput : s2.input = input := by
    rw [hzIn, StreamBridge.scanNextToken_input hcSeed h]
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  have hn : '\r' ∉ z.chars := by
    intro hm
    obtain ⟨pre, he, _⟩ := hz.input_prefix
    exact hLF (by rw [← hInput, he]; exact List.mem_append_right _ hm)
  obtain ⟨mid, hlines, ht⟩ := P728.land_of_refused hz h3 hk hs
  have hStop := P750.stop hc1 hq1 hal hpFlow hy h2 hz hW hn hlines ht
  rw [hi, ← hDashCol] at ht
  change rest = List.replicate k ' ' ++ y.chars at hGap
  cases k with
  | zero =>
    obtain ⟨r, hr, hbl⟩ := hd
    rw [hdash] at hr; cases hr
    have hb := hbl c (by rw [hGap, hW]; rfl)
    simp only [isBlankBool, isWhiteSpaceBool, isLineBreakBool, isSpaceBool, isTabBool,
      Bool.or_eq_true] at hb
    rcases hb with (hb | hb) | (hb | hb) <;> (have hb := beq_iff_eq.mp hb; subst hb; exact absurd hal (by decide))
  | succ a =>
    exact P746.dashTab hp hcol (by rw [hdash, hGap, hW]) hal hT hn hStop hlines ht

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
