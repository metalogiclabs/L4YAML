/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReturnRollback
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.ScalarCoupling L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.FlowCommentTypedStop
open L4YAML.Tests.Guards.GrammarNormalizedFold
open L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarFlowCommentNative
open L4YAML.Tests.Guards.ReturnImplicit
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Grammar
namespace L4YAML.Tests.Guards.ReturnOutside
/- Adapt Acceptance.Plain to the exact document boundary (including the
   follower) and discharge continuation requirements from the source. -/
inductive PlainNextLineOk (inFlow : Bool) (n : Nat) : SurfPos → SurfPos → Prop where
  | mk (s s_ws s₁ s₂ s₃ s₄ s' : SurfPos) :
      GStar SSWhite s s_ws →
      SBBreakOk s_ws s₁ →
      GStar (SLEmptyOk n) s₁ s₂ →
      SFlowLinePrefix n s₂ s₃ →
      s₃.chars.head? ≠ some '#' →
      ExactMarkerFree s₃ →
      PlainCharOk inFlow false s₃ s₄ →
      GStar (PlainEntryOk inFlow) s₄ s' →
      PlainNextLineOk inFlow n s s'
lemma notDocMarker_of_white {sp sp' : SurfPos} (hw : GStar SSWhite sp sp')
    (hsp : sp.chars.head? ≠ some ' ') (hdoc : ExactMarkerFree sp') : ExactMarkerFree sp := by
  cases hw with
  | nil => exact hdoc
  | cons _ _ _ h _ =>
    cases h with
    | space rest col => exact absurd rfl hsp
    | tab rest col => intro _ h; cases h <;> simp_all

/-- The block fold: break, `SLEmptyOk n` blank lines, `[69]` landing clearing the floor
    (`contentIndent ≤ n`), not a document marker.  Folds to `" "` or `k` line feeds. -/
lemma handleBlockLineBreak_accepts (sc : ScannerState) {n : Nat} {sp sp₁ sp₂ sp' : SurfPos}
    (content : String) (contentIndent : Nat)
    (hb : SBBreakOk sp sp₁) (hblank : GStar (SLEmptyOk n) sp₁ sp₂) (hpre : SFlowLinePrefix n sp₂ sp')
    (hcorr : ScannerSurfCorr sc sp) (hfloor : (n : Int) > sc.currentIndent)
    (hsp : sp'.chars.head? ≠ some ' ') (htab : sp'.chars.head? ≠ some '\t')
    (hnb : ∀ c, sp'.chars.head? = some c → isLineBreakBool c = false)
    (hci : contentIndent ≤ n) (hdoc : ExactMarkerFree sp') :
    ∃ k s', collectPlainScalar_handleBlockLineBreak sc content contentIndent sc.inputEnd =
        some (content ++ (if k > 0 then String.ofList (List.replicate k '\n') else " "), s') ∧
      ScannerSurfCorr s' sp' ∧ Keeps sc s' := by
  obtain ⟨h1, k1⟩ := consumeNewline_accepts sc hb hcorr
  have hfuel := fuel_of_corr h1
  obtain ⟨sc₂, k, hloop, h2, k2⟩ := skipBlankLinesLoop_accepts hblank (consumeNewline sc) 0
    (sc.inputEnd - (consumeNewline sc).offset + 1) sc.inputEnd sp' h1
    (by rw [k1.currentIndent]; exact hfloor) (flowLinePrefix_toGStar hpre) hsp htab hnb (by rw [← k1.2.1]; exact hfuel)
  obtain ⟨h3, _, k3⟩ := flowLinePrefix_accepts sc₂ hpre h2 hsp htab
    (by rw [(k1.trans k2).currentIndent]; exact hfloor)
  rcases hpre with ⟨_, _, hind, hopt⟩
  have hfuel₂ := fuel_of_corr h2
  obtain ⟨spa, ha, hw, hasp, hacol⟩ := skipSpacesLoop_prefix_accepts n sc₂ sp₂ _ sp'
    (sc₂.inputEnd - sc₂.offset) hind (GOpt_sepInLine_to_gstar hopt) h2 hsp (by omega)
  have hcol : ¬ ((skipSpaces sc₂).col < contentIndent) := by
    have := ha.col_eq; unfold skipSpaces; omega
  have hdb : atDocumentBoundary (skipSpaces sc₂) = false := by
    have hnd := notDocMarker_of_white hw hasp hdoc
    unfold skipSpaces
    exact boundary_false ha hnd
  refine ⟨k, _, ?_, h3, k1.trans (k2.trans k3)⟩
  unfold collectPlainScalar_handleBlockLineBreak
  simp only [hloop, Nat.zero_add, hcol, hdb, ite_false, Bool.false_eq_true]
  by_cases hk : k > 0 <;> simp [hk]

/-- Block-context fold step at a break: `collectPlainScalar_handleBlockLineBreak` lands at the
    `[134]` continuation, which must not start with `#` (`"a\n #b"` rolls back) and whose loop
    result must add content, else the scanner rolls back to the break. -/
lemma collectPlainScalarLoop_blockFold_step (sc : ScannerState) {n : Nat}
    {sp sp₁ sp₂ sp' : SurfPos} (content spaces : String) (contentIndent fuel : Nat)
    (hb : SBBreakOk sp sp₁) (hblank : GStar (SLEmptyOk n) sp₁ sp₂)
    (hpre : SFlowLinePrefix n sp₂ sp')
    (hcorr : ScannerSurfCorr sc sp) (hfloor : (n : Int) > sc.currentIndent)
    (hsp : sp'.chars.head? ≠ some ' ') (htab : sp'.chars.head? ≠ some '\t')
    (hnb : ∀ c, sp'.chars.head? = some c → isLineBreakBool c = false)
    (hhash : sp'.chars.head? ≠ some '#')
    (hci : contentIndent ≤ n) (hdoc : ExactMarkerFree sp') :
    ∃ k s', ScannerSurfCorr s' sp' ∧ Keeps sc s' ∧
      ∀ result,
        collectPlainScalarLoop s'
          (content ++ (if k > 0 then String.ofList (List.replicate k '\n') else " ")) ""
          fuel false contentIndent sc.inputEnd = .ok result →
        result.content.length >
          (content ++ (if k > 0 then String.ofList (List.replicate k '\n') else " ")).length →
        collectPlainScalarLoop sc content spaces (fuel + 1) false contentIndent sc.inputEnd =
          .ok result := by
  obtain ⟨k, s', hblk, hcorr', hk⟩ :=
    handleBlockLineBreak_accepts sc content contentIndent hb hblank hpre hcorr hfloor hsp htab
      hnb hci hdoc
  refine ⟨k, s', hcorr', hk, fun result hloop hlen => ?_⟩
  obtain ⟨c, rest, hs, hlb⟩ := hb.head
  obtain ⟨cs, col⟩ := sp
  simp only at hs; subst hs
  have hpeek : sc.peek? = some c := (peek_of_corr hcorr).1
  have hterm : collectPlainScalar_terminates? c sc content spaces false = none := by
    have hnd : NotDocMarker ⟨c :: rest, col⟩ := by
      cases hb <;> intro _ <;> exact ⟨fun r h => by simp at h, fun r h => by simp at h⟩
    have hdb : atDocumentBoundary sc = false := by
      simp [atDocumentBoundary, atDocumentStart_false_of_corr hcorr hnd,
        atDocumentEnd_false_of_corr hcorr hnd]
    cases hb <;> simp [collectPlainScalar_terminates?, hdb] <;> (intro _; decide)
  have hnotLe : ¬ (result.content.length ≤
      (content ++ (if k > 0 then String.ofList (List.replicate k '\n') else " ")).length) := by
    omega
  simp only [collectPlainScalarLoop, hpeek, hterm, hlb, ite_true, Bool.false_eq_true, ite_false,
    hblk]
  obtain ⟨chars, col⟩ := sp'
  cases chars with
  | nil => simp only [peek_none_of_corr hcorr', hloop, hnotLe, ite_false]
  | cons d tl =>
    have hpk := (peek_of_corr hcorr').1
    have hd : d ≠ '#' := by intro h; subst h; exact hhash rfl
    simp only [hpk]
    split
    · rename_i heq; exact absurd (Option.some.inj heq) hd
    · simp only [hloop, hnotLe, ite_false]
/-- Continuation lines in either context: fold each `PlainNextLineOk inFlow n` line, then the
    trailing white run and the stop (in-line, or a break the scanner rolls back to).  The
    content only grows, so no fold rolls back. -/
lemma collectPlainScalarLoop_nextLines {inFlow : Bool} {n : Nat} {sp sp' : SurfPos}
    (hnext : GStar (PlainNextLineOk inFlow n) sp sp') :
    ∀ (sc : ScannerState) (content : String) (contentIndent fuel ie : Nat) (sp'' : SurfPos)
      (hadWhite : Bool),
      ScannerSurfCorr sc sp → sc.inputEnd = ie → (n : Int) > sc.currentIndent →
      (inFlow = false → contentIndent ≤ n) →
      (inFlow = false → contentIndent = (max 0 (sc.currentIndent+1)).toNat) → sp.col > 0 →
      GStar SSWhite sp' sp'' →
      (PlainStopOk inFlow hadWhite sp''.chars ∨
        (inFlow = false ∧ ReturnRollback.Stop n contentIndent sp'') ∨
        (inFlow = true ∧ PlainFlowBreakStopOk n sp'')) →
      (hadWhite = true → sp''.chars.length < sp'.chars.length) →
      sp.chars.length < fuel →
      ∃ result,
        collectPlainScalarLoop sc content "" fuel inFlow contentIndent ie = .ok result ∧
        ScannerSurfCorr result.state sp'' ∧ Keeps sc result.state ∧
        content.length ≤ result.content.length := by
  induction hnext with
  | nil s =>
    intro sc content ci fuel ie sp'' hw hcorr hie hfloor hci hciEq hcol hwhite hstop hhw hfuel
    obtain ⟨sc₃, spaces₃, k₃, heq₃, hc₃, hk₃, hl₃, hs₃⟩ :=
      collectPlainScalarLoop_whites hwhite sc content "" inFlow ci ie hcorr hcol
    obtain ⟨f, hF⟩ : ∃ f, fuel = (f + 1) + k₃ := ⟨fuel - k₃ - 1, by omega⟩
    refine ⟨{ content, spaces := spaces₃, state := sc₃, terminated := true }, ?_, hc₃, hk₃,
      Nat.le_refl _⟩
    rw [hF, heq₃]
    have hfloor₃ : (n : Int) > sc₃.currentIndent := by rw [hk₃.currentIndent]; exact hfloor
    rcases hstop with hstop | ⟨hf, hbrk⟩ | ⟨hf, hbrk⟩
    · have hsp : hw = true → spaces₃.length > 0 := fun h => by
        have := hhw h; simp at hs₃; omega
      exact collectPlainScalarLoop_stops sc₃ content spaces₃ f inFlow ci ie hc₃ hstop hsp
    · subst hf
      have hie' : ie = sc₃.inputEnd := by rw [← hie, hk₃.2.1]
      subst hie'
      exact ReturnRollback.rewind sc₃ hc₃ hbrk hfloor₃ (hci rfl) (by rw [hk₃.currentIndent]; exact hciEq rfl) f content spaces₃
    · subst hf
      exact collectPlainScalarLoop_flowBreakStop sc₃ ie hc₃ hbrk hfloor₃ f content spaces₃
  | cons s₁ s₂ s₃ hstep _ ih =>
    intro sc content ci fuel ie sp'' hw hcorr hie hfloor hci hciEq hcol hwhite hstop hhw hfuel
    obtain ⟨_, s_ws, t₁, t₂, t₃, t₄, hws, hb, hblank, hpre, hhash, hdoc, hch, hent⟩ := hstep
    obtain ⟨scw, spaces', kw, heqw, hcw, hkw, hlw, _⟩ :=
      collectPlainScalarLoop_whites hws sc content "" inFlow ci ie hcorr hcol
    obtain ⟨hsp, htab, hnb⟩ := hch.landing_ok hhash
    have hl₁ := hb.length_lt
    have hl₂ := GStar_SLEmptyOk_length hblank
    have hl₃ := flowLinePrefix_length hpre
    obtain ⟨hl₄, hcol₄⟩ := hch.len_col
    have hfold : ∃ folded s', ScannerSurfCorr s' t₂ ∧ Keeps scw s' ∧
        ∀ result,
          collectPlainScalarLoop s' (content ++ folded) "" (fuel - kw - 1) inFlow ci ie =
            .ok result →
          result.content.length > (content ++ folded).length →
          collectPlainScalarLoop scw content spaces' (fuel - kw - 1 + 1) inFlow ci ie =
            .ok result := by
      cases inFlow with
      | false =>
        obtain ⟨k, s', hc', hk', hstepF⟩ :=
          collectPlainScalarLoop_blockFold_step scw content spaces' ci (fuel - kw - 1) hb hblank
            hpre hcw (by rw [hkw.currentIndent]; exact hfloor) hsp htab hnb hhash (hci rfl) hdoc
        rw [hkw.2.1, hie] at hstepF
        exact ⟨_, s', hc', hk', hstepF⟩
      | true =>
        obtain ⟨folded, s', hc', hk', hstepF⟩ :=
          collectPlainScalarLoop_flowFold_step scw content spaces' ci (fuel - kw - 1) ie hb hblank
            hpre hcw (by rw [hkw.currentIndent]; exact hfloor) hsp htab hnb hhash
        exact ⟨folded, s', hc', hk', hstepF⟩
    obtain ⟨folded, s', hc', hk', hstepF⟩ := hfold
    obtain ⟨c, heqc, hcc, hkc⟩ :=
      collectPlainScalarLoop_char_step s' _ "" ci ie hch hc'
        (fun _ => boundary_false hc' hdoc) (fun _ => rfl)
    obtain ⟨sc₂, content₂, k₂, heq₂, hc₂, hk₂, hl₅, hcl₂, hlen₂⟩ :=
      collectPlainScalarLoop_entries hent s'.advance _ ci ie hcc (by omega)
    obtain ⟨result, hloop, hcr, hkr, hlr⟩ :=
      ih sc₂ content₂ ci (fuel - kw - 2 - k₂) ie sp'' hw hc₂
        (by rw [hk₂.2.1, hkc.2.1, hk'.2.1, hkw.2.1, hie])
        (by rw [((hkw.trans hk').trans (hkc.trans hk₂)).currentIndent]; exact hfloor)
        hci (by rw [((hkw.trans hk').trans (hkc.trans hk₂)).currentIndent]; exact hciEq) (by omega) hwhite hstop hhw (by omega)
    have hX : (content ++ folded ++ "" ++ String.singleton c).length =
        (content ++ folded).length + 1 := by
      simp [String.length_append]
    have hcf : content.length ≤ (content ++ folded).length := by simp [String.length_append]
    rw [hX] at hlen₂
    refine ⟨result, ?_, hcr, (((hkw.trans hk').trans hkc).trans hk₂).trans hkr, by omega⟩
    rw [show fuel = (fuel - kw - 1 + 1) + kw by omega, heqw]
    apply hstepF result
    · rw [show fuel - kw - 1 = (fuel - kw - 2 - k₂ + k₂) + 1 by omega, heqc, heq₂]; exact hloop
    · omega

/-- Multi-line plain-scalar converse, `[135]` narrowed, both contexts: a `PlainOneLineOk` first
    line, `PlainNextLineOk` continuation lines, the trailing white run, then an in-line
    `PlainStopOk` stop or a break the scanner rolls back to (`ReturnRollback.Stop` in block context,
    `PlainFlowBreakStopOk` in flow context).  `hfloor`/`hci`: the continuation floor `n` clears
    the current indent and, in block context, the scanner's content indent (`"a\n b"` under
    indent 1 refutes the converse; in flow context it is a hard `underIndentedScalar`). -/
lemma scanPlainScalar_accepts_multi (sc : ScannerState) {n : Nat} {sp sp₁ sp' sp'' : SurfPos}
    {hadWhite : Bool}
    (hcorr : ScannerSurfCorr sc sp)
    (hder : PlainOneLineOk sc.inFlow sp sp₁)
    (hnext : GStar (PlainNextLineOk sc.inFlow n) sp₁ sp')
    (hwhite : GStar SSWhite sp' sp'')
    (hstop : PlainStopOk sc.inFlow hadWhite sp''.chars ∨
      (sc.inFlow = false ∧ ReturnRollback.Stop n (max 0 (sc.currentIndent + 1)).toNat sp'') ∨
      (sc.inFlow = true ∧ PlainFlowBreakStopOk n sp''))
    (hhw : hadWhite = true → sp''.chars.length < sp'.chars.length)
    (hdoc : sc.col = 0 → atDocumentBoundary sc = false)
    (hfloor : (n : Int) > sc.currentIndent)
    (hci : sc.inFlow = false → (max 0 (sc.currentIndent + 1)).toNat ≤ n) :
    ∃ s' content, scanPlainScalar sc = .ok s' ∧ ScannerSurfCorr s' sp'' ∧
      s'.tokens = sc.tokens.push { pos := sc.currentPos, val := .scalar content .plain } := by
  have ⟨s₁, hf, hstar⟩ : ∃ s₁, PlainFirstOk sc.inFlow sp s₁ ∧
      GStar (PlainEntryOk sc.inFlow) s₁ sp₁ :=
    match sp, sp₁, hder with
    | _, _, .mk _ s₁ _ hf hstar => ⟨s₁, hf, hstar⟩
  have hfuel := fuel_of_corr hcorr
  obtain ⟨hl₁, hcol₁⟩ := hf.len_col
  obtain ⟨c, heq₁, hc₁, hk₁⟩ :=
    collectPlainScalarLoop_first_step sc (inFlow := sc.inFlow) (sp := sp) (sp' := s₁)
      (if sc.inFlow then sc.col else (max 0 (sc.currentIndent + 1)).toNat) sc.inputEnd hf hcorr hdoc
  obtain ⟨sc₂, content₂, k₂, heq₂, hc₂, hk₂, hl₂, hcl₂, _⟩ :=
    collectPlainScalarLoop_entries hstar sc.advance (String.singleton c)
      (if sc.inFlow then sc.col else (max 0 (sc.currentIndent + 1)).toNat) sc.inputEnd hc₁
      (by omega)
  have hstop' : PlainStopOk sc.inFlow hadWhite sp''.chars ∨
      (sc.inFlow = false ∧ ReturnRollback.Stop n
        (if sc.inFlow then sc.col else (max 0 (sc.currentIndent + 1)).toNat) sp'') ∨
      (sc.inFlow = true ∧ PlainFlowBreakStopOk n sp'') := by
    rcases hstop with h | ⟨hf, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hf, by rw [hf]; simpa using h⟩)
    · exact Or.inr (Or.inr h)
  obtain ⟨⟨rc, rs, rst, rt⟩, hloop₃, hcr, hkr, _⟩ :=
    collectPlainScalarLoop_nextLines hnext sc₂ content₂
      (if sc.inFlow then sc.col else (max 0 (sc.currentIndent + 1)).toNat)
      ((sc.inputEnd - sc.offset + 1) * 2 - (k₂ + 1)) sc.inputEnd sp'' hadWhite hc₂
      (hk₁.trans hk₂).2.1 (by rw [(hk₁.trans hk₂).currentIndent]; exact hfloor)
      (fun hf => by rw [hf]; simpa using hci hf) (by intro hf; rw [(hk₁.trans hk₂).currentIndent,hf]; simp) (by omega) hwhite hstop' hhw (by omega)
  simp only at hcr hkr
  have hk := hk₁.trans (hk₂.trans hkr)
  have hloop : collectPlainScalarLoop sc "" "" ((sc.inputEnd - sc.offset + 1) * 2)
      sc.inFlow (if sc.inFlow then sc.col else (max 0 (sc.currentIndent + 1)).toNat) sc.inputEnd =
      .ok { content := rc, spaces := rs, state := rst, terminated := rt } := by
    rw [show (sc.inputEnd - sc.offset + 1) * 2 =
      (((sc.inputEnd - sc.offset + 1) * 2 - (k₂ + 1)) + k₂) + 1 by omega, heq₁, heq₂]
    exact hloop₃
  refine ⟨{ rst.emitAt sc.currentPos (.scalar (trimTrailingWS rc) .plain) with
      simpleKeyAllowed := false, needIndentCheck := false }, trimTrailingWS rc, ?_,
    corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hcr), ?_⟩
  · unfold scanPlainScalar
    simp only [hloop, bind, Except.bind]
  · simp [ScannerState.emitAt, hk.1]
lemma nextLine_exact {n : Nat} {q r : SurfPos}
    (h : SSNsPlainNextLine n .flowOut q r) (hfree : SForbiddenFree q r) :
    PlainNextLineOk false n q r := by
  cases h with
  | mk _ ws b e a first hw hb he hpre hch hrest =>
    obtain ⟨ch,tail,col,hpos,hpos',h1,h2,h3⟩ := plainChar_pos hch
    have hstop : SepStop e := by rw [hpos]; exact ⟨h1,h2,h3⟩
    have hne : e.chars≠[] := by rw [hpos]; simp
    obtain ⟨_,hnlf⟩ := prefix_nonempty_nonlf hpre hne hstop
    obtain ⟨b',hb',he'⟩ := normalized_fold_break hb he hnlf
    have hhash : e.chars.head? ≠ some '#' := by rw [hpos]; simp [h3]
    have hwS := gstar_suffix (fun _ _ h => sswhite_suffix h) hw
    have hbS := sbBreak_suffix hb
    have heS := gstar_suffix (fun _ _ h => sLEmpty_suffix h) he
    have hpreS := sFlowLinePrefix_suffix hpre
    have hqS := hbS.trans hwS
    have hqB := heS.trans hqS
    have hqE := hpreS.trans hqB
    have hwslen := hwS.length_le
    have hblen : ws.chars.length < q.chars.length := by cases hb <;> simp_all <;> omega
    have helen := heS.length_le
    have hprelen := hpreS.length_le
    have hrestlen := (gstar_suffix (fun _ _ h => snbNsPlainInLineEntry_suffix h) hrest).length_le
    have hcharlen : a.chars.length < e.chars.length := by rw [hpos,hpos']; simp
    have hline : Good q.chars e := by
      have hgood := (sbBreak_ls hb) q.chars hwS (by
        apply (gstar_ls sswhite_ls (fun _ _ h => sswhite_suffix h)) hw q.chars (List.suffix_refl _)
        intro _ hlt; omega)
      have hgood' := (gstar_ls sLEmpty_ls (fun _ _ h => sLEmpty_suffix h)) he q.chars hqS hgood
      exact sFlowLinePrefix_ls hpre q.chars hqB hgood'
    have hdoc := marker_free_inside hfree hqE hline (by omega) (by omega)
    exact .mk _ _ _ _ _ _ _ hw hb' he' hpre hhash hdoc (block_char_ok (Or.inr rfl) hch)
      (block_entries_ok (Or.inr rfl) hrest (by cases hch <;> simp_all <;> omega))

lemma nextLines_exact {n : Nat} {q r : SurfPos}
    (h : GStar (SSNsPlainNextLine n .flowOut) q r) (hcol : 1≤q.col)
    (hfree : SForbiddenFree q r) : GStar (PlainNextLineOk false n) q r := by
  induction h with
  | nil => exact .nil _
  | cons a b d hh ht ih =>
    have hbcol := steps_col (nextLine_steps hh) hcol
    have htail := gstar_suffix (fun _ _ h => ssNsPlainNextLine_suffix h) ht
    have hshort := L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree.shorten hfree htail.length_le
    obtain ⟨pre,hpre⟩ := ssNsPlainNextLine_suffix hh
    have hf : SForbiddenFree b d := hfree.restrict hpre.symm (by intro hz; omega)
    exact .cons _ _ _ (nextLine_exact hh hshort) (ih hbcol hf)

lemma first_line_lt {q r : SurfPos} (h : SNsPlainOneLine .flowOut q r) :
    r.chars.length < q.chars.length := by
  cases h with
  | mk _ a hf hs =>
    have hh := (gstar_suffix (fun _ _ h => snbNsPlainInLineEntry_suffix h) hs).length_le
    cases hf <;> simp_all <;> omega

lemma outside_scalar {n : Nat} {q f z : SurfPos} (sc : ScannerState)
    (hflow : sc.inFlow=false) (hcorr : ScannerSurfCorr sc q)
    (hder : SNsPlain n .flowOut q f) (hwhite : GStar SSWhite f z)
    (hw : Bool) (hhw : hw=true → z.chars.length < f.chars.length)
    (hstop : PlainStopOk false hw z.chars ∨ ReturnRollback.Stop n (max 0 (sc.currentIndent+1)).toNat z)
    (hfloor : (n : Int)>sc.currentIndent)
    (hfree : SForbiddenFree q f) :
    ∃ t content, scanPlainScalar sc=.ok t ∧ ScannerSurfCorr t z ∧
      t.tokens=sc.tokens.push {pos:=sc.currentPos,val:=.scalar content .plain} := by
  change SNsPlainMultiLine n .flowOut q f at hder
  cases hder with
  | mk _ _ hfirst hnext =>
    have hfirstlt := first_line_lt hfirst
    have htail := gstar_suffix (fun _ _ h => ssNsPlainNextLine_suffix h) hnext
    have hlt : f.chars.length < q.chars.length := by have := htail.length_le; omega
    have hdoc : sc.col=0 → atDocumentBoundary sc=false := fun _ => boundary_false hcorr (forbidden_head hfree hlt)
    obtain ⟨first,hf,hs⟩ := oneLine_steps (n:=n) hfirst
    have hcol := steps_col hs (first_col hf)
    obtain ⟨pre,hpre⟩ := snsPlainOneLine_suffix hfirst
    have hfree' := hfree.restrict hpre.symm (by intro hz; omega)

    refine scanPlainScalar_accepts_multi (n:=n) (sp₁:=_) (hadWhite:=hw) sc hcorr ?_ (by rw [hflow]; exact nextLines_exact hnext hcol hfree') hwhite ?_ hhw hdoc hfloor (by intro; omega)
    · rw [hflow]; exact block_one_line_ok (Or.inr rfl) hfirst
    · rw [hflow]; simpa using hstop
#print axioms outside_scalar
end L4YAML.Tests.Guards.ReturnOutside
