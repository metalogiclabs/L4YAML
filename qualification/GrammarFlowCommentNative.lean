import GrammarFlowSeparationNative
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarFlowSeparationNative
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleNative
namespace L4YAML.Tests.Guards.GrammarFlowCommentNative

/-- A real comment or blank line pays the tab check regardless of its
indentation. This is the other branch of the shared native preprocessing
gate, not an assumed successful whitespace walk. -/
theorem ws_before_comment_or_break {s : ScannerState} {q r : SurfPos} {c : Char}
    (hc : ScannerSurfCorr s q) (hw : GStar SSWhite q r)
    (hhead : r.chars.head?=some c) (htrivia : c='#' ∨ isLineBreakBool c=true)
    (hf : s.inFlow=true) :
    ∃ t, skipToContentWs s=.ok t ∧ ScannerSurfCorr t r ∧ Keeps s t := by
  have hsp : r.chars.head? ≠ some ' ' := by
    intro he
    have hh := Option.some.inj (hhead.symm.trans he)
    subst c; simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at htrivia
  have htab : r.chars.head? ≠ some '\t' := by
    intro he
    have hh := Option.some.inj (hhead.symm.trans he)
    subst c; simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at htrivia
  unfold skipToContentWs
  split
  · have hf' : (skipSpaces s).inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [skipSpaces_preserves_flowLevel]; exact hf
    have hk : Keeps s (skipSpaces s) := keeps_skipSpacesLoop _ s
    obtain ⟨z,hz,hwhite,hs, _⟩ := skipSpacesLoop_prefix_accepts 0 s q q r (s.inputEnd-s.offset)
      (.zero _) hw hc hsp (by have := fuel_of_corr hc; omega)
    obtain ⟨hfin,hkeep⟩ := skipWhitespace_accepts (skipSpaces s) hwhite hz hsp htab
    have hp := (peek_eq_head_of_corr hfin).trans hhead
    simp only [hf',Bool.not_true,Bool.false_and,Bool.false_or]
    split
    · split
      · rw [hp]
        rcases htrivia with rfl|hb
        · exact ⟨_,rfl,hfin,hk.trans hkeep⟩
        · have he : c='\n' ∨ c='\r' := by
            simpa [isLineBreakBool,isLineFeedBool,isCarriageReturnBool,Bool.or_eq_true,beq_iff_eq] using hb
          rcases he with rfl|rfl <;> exact ⟨_,rfl,hfin,hk.trans hkeep⟩
      · rename_i hntab
        have he : (skipSpaces s).peek? ≠ some '\t' := by simpa using hntab
        cases hwhite with
        | nil => exact ⟨_,rfl,hz,hk⟩
        | cons _ _ _ hch _ =>
          cases hch with
          | space rest col => simp at hs
          | tab rest col =>
            have ht := peek_eq_head_of_corr hz
            change (skipSpacesLoop s (s.inputEnd-s.offset)).peek? ≠ some '\t' at he
            exact False.elim (he (by simpa using ht))
    · exact ⟨_,rfl,hfin,hk.trans hkeep⟩
  · obtain ⟨hfin,hk⟩ := skipWhitespace_accepts s hw hc hsp htab
    exact ⟨_,rfl,hfin,hk⟩

lemma collect_comment_source {sp sp' : SurfPos} (h : GStar SCommentChar sp sp')
    (hstop : ∀ c, sp'.chars.head? = some c → isLineBreakBool c = true) :
    ∀ (sc : ScannerState) (text : String) (fuel : Nat),
      ScannerSurfCorr sc sp → sp.chars.length ≤ fuel →
      ScannerSurfCorr (collectCommentTextLoop sc text fuel).2 sp' ∧
        Keeps sc (collectCommentTextLoop sc text fuel).2 := by
  induction h with
  | nil s =>
    intro sc text fuel hcorr _
    cases fuel with
    | zero => simp only [collectCommentTextLoop]; exact ⟨hcorr, Keeps.refl sc⟩
    | succ f =>
      obtain ⟨chars, col⟩ := s
      cases chars with
      | nil => simp only [collectCommentTextLoop, peek_none_of_corr hcorr]; exact ⟨hcorr, Keeps.refl sc⟩
      | cons c tl =>
        have hpk := (peek_of_corr hcorr).1
        simp only [collectCommentTextLoop, hpk, hstop c rfl, ite_true]
        exact ⟨hcorr, Keeps.refl sc⟩
  | cons s₁ s₂ s₃ hstep _ ih =>
    intro sc text fuel hcorr hfuel
    cases hstep with
    | mk c rest col hc =>
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
        have hpk := (peek_of_corr hcorr).1
        have hcc : isLineBreakBool c = false := by
          unfold isCommentTextChar at hc
          have he := isLineBreak_iff c
          cases hbb : isLineBreakBool c <;> simp_all
        have hnl : c ≠ '\n' := by intro e; subst e; exact absurd hcc (by decide)
        have hcr : c ≠ '\r' := by intro e; subst e; exact absurd hcc (by decide)
        obtain ⟨hc', hk⟩ := ih hstop sc.advance (text.push c) f (advance_corr hcorr hnl hcr)
          (by dsimp only at hfuel ⊢; simp only [List.length_cons] at hfuel; omega)
        simp only [collectCommentTextLoop, hpk, hcc, Bool.false_eq_true, ite_false]
        exact ⟨hc', (keeps_advance sc).trans hk⟩


lemma GStar_SSWhite_chars {s s' : SurfPos} (h : GStar SSWhite s s') :
    ∃ ws : List Char, s.chars = ws ++ s'.chars ∧ ∀ c ∈ ws, isWhiteSpaceBool c = true := by
  induction h with
  | nil s => exact ⟨[], rfl, by simp⟩
  | cons s₁ s₂ s₃ hstep _ ih =>
    obtain ⟨ws, hws, hall⟩ := ih
    cases hstep with
    | space rest col =>
      refine ⟨' ' :: ws, ?_, ?_⟩
      · dsimp only at hws ⊢; rw [hws]; rfl
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · decide
        · exact hall c hc
    | tab rest col =>
      refine ⟨'\t' :: ws, ?_, ?_⟩
      · dsimp only at hws ⊢; rw [hws]; rfl
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · decide
        · exact hall c hc

lemma corr_of_comments {sc : ScannerState} {sp : SurfPos} (hcorr : ScannerSurfCorr sc sp)
    (cs : Array (YamlPos × String)) : ScannerSurfCorr { sc with comments := cs } sp :=
  ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix, hcorr.indent_cols_nonneg, hcorr.line_col⟩

/-- After `skipWhitespace` over a non-empty white run, the character behind the scanner is white. -/
lemma peekBack_white_of_whites {sc sc₁ : ScannerState} {s s₁ : SurfPos}
    (hcorr : ScannerSurfCorr sc s) (hc₁ : ScannerSurfCorr sc₁ s₁) (hin : sc₁.input = sc.input)
    (hw : GPlus SSWhite s s₁) :
    ∃ w, sc₁.peekBack? = some w ∧ isWhiteSpaceBool w = true := by
  obtain ⟨ws, hws, hall⟩ := GStar_SSWhite_chars (GPlus.toGStar hw)
  have hne : ws ≠ [] := by
    rintro rfl
    cases hw with
    | mk s₂ _ hstep hrest =>
      have hlen := GStar_SSWhite_length hrest
      have hlw := congrArg List.length hws
      cases hstep <;> simp at hlw hlen <;> omega
  obtain ⟨pre, hsplit, hoff⟩ := hcorr.input_prefix
  obtain ⟨pre₁, hsplit₁, hoff₁⟩ := hc₁.input_prefix
  have hpre₁ : pre₁ = pre ++ ws := by
    have h2 : sc₁.input.toList = (pre ++ ws) ++ s₁.chars := by
      rw [hin, hsplit, hws, List.append_assoc]
    exact List.append_cancel_right (hsplit₁.symm.trans h2)
  have hne₁ : pre₁ ≠ [] := by rw [hpre₁]; simp [hne]
  refine ⟨pre₁.getLast hne₁, peekBack_eq_last_prefix hsplit₁ hoff₁ hne₁, ?_⟩
  have hlast : pre₁.getLast hne₁ = ws.getLast hne := by
    subst hpre₁
    first
      | exact List.getLast_append_of_ne_nil _ hne
      | exact List.getLast_append_of_ne_nil hne
      | simp [List.getLast_append_of_ne_nil, hne]
  rw [hlast]
  exact hall _ (List.getLast_mem hne)

lemma anchor_hash {a m : SurfPos} (h : SCNbCommentText a m) : ∃ rest col, a=⟨'#'::rest,col⟩ := by cases h; exact ⟨_,_,rfl⟩

/-- Consume an actual original comment, including the exact raw-separator
gate. A positive-column hash is justified by the source-provided nonempty
white run rather than by a permissive logical skip. -/
theorem comment_from_source {s : ScannerState} {q a m : SurfPos}
    (hc : ScannerSurfCorr s q) (hsep : SSeparateInLine q a)
    (hcomment : SCNbCommentText a m) (hstop : ∀ c, m.chars.head?=some c → isLineBreakBool c=true)
    (hf : s.inFlow=true) :
    ∃ w, skipToContentWs s=.ok w ∧
      ScannerSurfCorr (skipToContentComment w) m ∧ Keeps s (skipToContentComment w) := by
  obtain ⟨rest,col,ha⟩ := anchor_hash hcomment
  subst a
  obtain ⟨w,hw,hcw,hkeep⟩ := ws_before_comment_or_break hc (whites_of_separateInLine hsep) rfl (.inl rfl) hf
  have hp := (peek_of_corr hcw).1
  have hok : CommentOk w := by
    cases hsep with
    | whites _ _ hplus =>
      obtain ⟨ch,hpb,hwhite⟩ := peekBack_white_of_whites hc hcw (skipToContentWs_input _ _ hw) hplus
      exact .inr (.inr ⟨ch,hpb,by simp [hwhite]⟩)
    | startOfLine => exact .inl hcw.col_eq.symm
  cases hcomment with
  | mk _ _ _ ht =>
    have hc' := advance_corr hcw (by decide) (by decide)
    obtain ⟨hfin,hk⟩ := collect_comment_source ht hstop w.advance ""
      (w.advance.inputEnd-w.advance.offset) hc' (by have := fuel_of_corr hc'; omega)
    have hb : (w.col == 0 || match w.peekBack? with | some c => isWhiteSpaceBool c || isLineBreakBool c || c == '\uFEFF' | none => true)=true := by
      rcases hok with he|he|⟨ch,he,hb⟩
      · simp [he]
      · simp [he]
      · simp [he,hb]
    generalize hcl : collectCommentTextLoop w.advance "" (w.advance.inputEnd-w.advance.offset) = pair at hfin hk
    obtain ⟨text,sc'⟩ := pair
    have hskip : skipToContentComment w = {sc' with comments := sc'.comments.push (w.currentPos,text)} := by
      unfold skipToContentComment
      simp only [hp,hcl]
      split <;> simp_all
    refine ⟨w,hw,?_,?_⟩
    · rw [hskip]; exact corr_of_comments hfin _
    · rw [hskip]; exact (hkeep.trans (keeps_advance w)).trans ⟨hk.1,hk.2.1,hk.2.2⟩

/-- A grammar comment/blank line whose line break has been coalesced exactly
as the native scanner's CR/LF rule. -/
inductive Line : SurfPos → SurfPos → Prop where
  | blank {s a m} : GStar SSWhite s a → SBBreakOk a m → Line s m
  | comment {s a b m} : SSeparateInLine s a → SCNbCommentText a b → SBBreakOk b m → Line s m

lemma Line.length_lt {s m : SurfPos} (h : Line s m) : m.chars.length < s.chars.length := by
  cases h with
  | blank hw hb => have h1 := (gstar_suffix (fun _ _ h => sswhite_suffix h) hw).length_le; have h2 := hb.length_lt; omega
  | comment hsep hc hb =>
    have h1 := (sSeparateInLine_suffix hsep).length_le
    have h2 := (scNbCommentText_suffix hc).length_le
    have h3 := hb.length_lt
    omega

/-- A real normalized line constructs one exact native loop iteration;
success of the remaining loop is neither assumed nor inferred. -/
theorem native_line_step {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (hf : s.inFlow=true) (h : Line q r) :
    ∃ t, ScannerSurfCorr t r ∧ t.inFlow=true ∧ Keeps s t ∧
      ∀ fuel, skipToContentLoop s (fuel+1)=skipToContentLoop t fuel := by
  cases h with
  | blank hw hb =>
    rename_i a
    obtain ⟨c,rest,he,hlb⟩ := hb.head
    have hhead : a.chars.head?=some c := by rw [he]; rfl
    obtain ⟨w,hws,hcw,hk⟩ := ws_before_comment_or_break hc hw hhead (.inr hlb) hf
    have hp := (peek_eq_head_of_corr hcw).trans hhead
    have hh : c ≠ '#' := by intro he; subst c; simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at hlb
    have hid : skipToContentComment w=w := by simp [skipToContentComment,hp,hh]
    obtain ⟨hc',hk'⟩ := consumeNewline_accepts w hb hcw
    have hflow : (consumeNewline w).inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [consumeNewline_preserves_flowLevel,skipToContentWs_preserves_flowLevel _ _ hws]; exact hf
    exact ⟨_,hc',hflow,hk.trans hk',fun fuel => by simp [skipToContentLoop,hws,hid,hp,hlb,hflow]⟩
  | comment hsep hcm hb =>
    rename_i a b
    obtain ⟨c,rest,he,hlb⟩ := hb.head
    have hhead : b.chars.head?=some c := by rw [he]; rfl
    have hstop : ∀ d, b.chars.head?=some d → isLineBreakBool d=true := by
      intro d hd; rw [hhead] at hd; cases hd; exact hlb
    obtain ⟨w,hws,hcw,hk⟩ := comment_from_source hc hsep hcm hstop hf
    have hp := (peek_eq_head_of_corr hcw).trans hhead
    obtain ⟨hc',hk'⟩ := consumeNewline_accepts (skipToContentComment w) hb hcw
    have hflow : (consumeNewline (skipToContentComment w)).inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [consumeNewline_preserves_flowLevel,skipToContentComment_preserves_flowLevel,skipToContentWs_preserves_flowLevel _ _ hws]; exact hf
    exact ⟨_,hc',hflow,hk.trans hk',fun fuel => by simp [skipToContentLoop,hws,hp,hlb,hflow]⟩

/-- Compose all real comment/blank lines with the final source prefix.
All native loop states and fuel consumption are constructed. -/
theorem normalized_loop {n : Nat} {q a : SurfPos} (h : GStar Line q a) :
    ∀ {s : ScannerState} {r : SurfPos} {c : Char} (fuel : Nat),
      ScannerSurfCorr s q → s.inFlow=true → s.currentIndent < (n : Int) →
      FinalWhite n a r → SepStop r → r.chars.head?=some c →
      fuel ≥ q.chars.length+1 →
      ∃ w, skipToContentLoop s fuel=.ok w ∧ ScannerSurfCorr w r ∧ Keeps s w := by
  induction h with
  | nil q =>
    intro s r c fuel hc hf hi hwhite hstop hhead hfu
    obtain ⟨w,hw,hcw,hk⟩ := ws_from_source hc hwhite hf hi hstop
    have hp := (peek_eq_head_of_corr hcw).trans hhead
    have hnb : isLineBreakBool c=false := by
      obtain ⟨cs,col⟩ := r
      cases cs with
      | nil => simp at hhead
      | cons d ds => simp at hhead; subst d; simp [SepStop] at hstop
                     simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool,hstop]
    have hh : c ≠ '#' := by
      obtain ⟨cs,col⟩ := r
      cases cs with
      | nil => simp at hhead
      | cons d ds => simp at hhead; subst d; simp [SepStop] at hstop; exact hstop.2.2
    have hid : skipToContentComment w=w := by simp [skipToContentComment,hp,hh]
    cases fuel with
    | zero => omega
    | succ f => exact ⟨w,by simp [skipToContentLoop,hw,hid,hp,hnb],hcw,hk⟩
  | cons a b d hl _ ih =>
    intro s r c fuel hc hf hi hwhite hstop hhead hfu
    obtain ⟨t,hct,hft,hkt,he⟩ := native_line_step hc hf hl
    have hlt := hl.length_lt
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨w,hw,hcw,hkw⟩ := ih f hct hft (by rw [hkt.currentIndent]; exact hi) hwhite hstop hhead (by omega)
      exact ⟨w,(he f).trans hw,hcw,hkt.trans hkw⟩

/-- Source lines before native normalization. EOF is not a line here:
this separator ends at a real significant token, so no comment ended the
input. -/
inductive RawLine : SurfPos → SurfPos → Prop where
  | blank {s a m} : GStar SSWhite s a → SBBreak a m → RawLine s m
  | comment {s a b m} : SSeparateInLine s a → SCNbCommentText a b → SBBreak b m → RawLine s m

lemma raw_slComment {s m : SurfPos} (h : SLComment s m) (hne : m.chars≠[]) : RawLine s m := by
  cases h
  rename_i a b hsep hopt hend
  have hb : SBBreak b m := by cases hend with
    | eof => simp at hne
    | «break» _ _ h => exact h
  cases hopt with
  | none => exact .blank (whites_of_separateInLine hsep) hb
  | some _ hc => exact .comment hsep hc hb

lemma raw_ssbComment {s m : SurfPos} (h : SSBComment s m) (hne : m.chars≠[]) : RawLine s m := by
  cases h with
  | noSep _ hend =>
    cases hend with
    | eof => simp at hne
    | «break» _ _ h => exact .blank (.nil _) h
  | withSep _ _ _ hsep hopt hend => exact raw_slComment (.mk _ _ _ _ hsep hopt hend) hne

lemma raw_comments {s m : SurfPos} (h : SSLComments s m) (hne : m.chars≠[]) : GStar RawLine s m := by
  have all : ∀ {a b : SurfPos}, GStar SLComment a b → b.chars≠[] → GStar RawLine a b := by
    intro a b h hb
    induction h with
    | nil => exact .nil _
    | cons a b d h hr ih =>
      have hm : b.chars≠[] := by
        intro he
        have hh := (gstar_suffix (fun _ _ h => slComment_suffix h) hr).length_le
        rw [he] at hh; simp at hh; exact hb (by simpa using hh)
      exact .cons _ _ _ (raw_slComment h hm) (ih hb)
  cases h with
  | startOfLine _ _ h => exact all h hne
  | withComment _ b _ hl hr =>
    have hm : b.chars≠[] := by
      intro he
      have hh := (gstar_suffix (fun _ _ h => slComment_suffix h) hr).length_le
      rw [he] at hh; simp at hh; exact hne (by simpa using hh)
    exact .cons _ _ _ (raw_ssbComment hl hm) (all hr hne)

/-- A CR followed by LF has one native break. If the source derivation
uses the lone-CR alternative, consume its following empty LF line as part
of the same native break. -/
lemma break_normalize {s m : SurfPos} (h : SBBreak s m) :
    SBBreakOk s m ∨ ∃ tail, m=⟨'\n'::tail,0⟩ ∧ SBBreakOk s ⟨tail,0⟩ := by
  cases h with
  | lf rest col => exact .inl (.lf rest col)
  | crLf rest col => exact .inl (.crLf rest col)
  | cr rest col =>
    cases rest with
    | nil => exact .inl (.cr [] col (by simp))
    | cons c cs =>
      by_cases he : c='\n'
      · subst c; exact .inr ⟨cs,rfl,.crLf cs col⟩
      · exact .inl (.cr (c::cs) col (by simp [he]))

lemma raw_normalize {s m : SurfPos} (h : RawLine s m) :
    Line s m ∨ ∃ tail, m=⟨'\n'::tail,0⟩ ∧ Line s ⟨tail,0⟩ := by
  cases h with
  | blank hw hb =>
    rcases break_normalize hb with h|⟨t,he,h⟩
    · exact .inl (.blank hw h)
    · exact .inr ⟨t,he,.blank hw h⟩
  | comment hs hc hb =>
    rcases break_normalize hb with h|⟨t,he,h⟩
    · exact .inl (.comment hs hc h)
    · exact .inr ⟨t,he,.comment hs hc h⟩

lemma line_lf {tail : List Char} {f : SurfPos} (h : Line ⟨'\n'::tail,0⟩ f) : f=⟨tail,0⟩ := by
  cases h with
  | blank hw hb =>
    cases hw with
    | nil => cases hb; rfl
    | cons _ _ _ hc _ => cases hc
  | comment hs hc hb =>
    cases hs with
    | whites _ _ hp => cases hp; cases ‹SSWhite _ _›
    | startOfLine => cases hc

/-- Coalesce every possible original CRLF split, using actual source lines.
The significant landing ensures the final prefix cannot stop at an LF. -/
theorem normalize_lines {s f : SurfPos} (h : GStar RawLine s f) (hf : f.chars.head? ≠ some '\n') :
    GStar Line s f := by
  induction h with
  | nil => exact .nil _
  | cons a b d hl hr ih =>
    have ht := ih hf
    rcases raw_normalize hl with h | ⟨tail,he,h⟩
    · exact .cons _ _ _ h ht
    · subst b
      cases ht with
      | nil => simp at hf
      | cons _ _ _ hnext hrest =>
        have he := line_lf hnext
        subst he
        exact .cons _ _ _ h hrest

lemma prefix_nonempty_nonlf {n : Nat} {a r : SurfPos}
    (h : SFlowLinePrefix n a r) (hr : r.chars≠[]) (hs : SepStop r) :
    a.chars≠[] ∧ a.chars.head?≠some '\n' := by
  have hlf : r.chars.head? ≠ some '\n' := by
    obtain ⟨cs,col⟩ := r
    cases cs with
    | nil => simp
    | cons ch ds => simp [SepStop] at hs; exact by simp [hs]
  have hw := flowLinePrefix_toGStar h
  cases hw with
  | nil => exact ⟨hr,hlf⟩
  | cons _ _ _ hch _ => cases hch <;> simp

/-- Exact native preprocessing from any original optional flow separation:
inline, comment-delimited, tabs on trivia lines, normalized CRLF, and the
true n-space final prefix. There is no assumed successful preprocessing. -/
theorem flow_preprocess_from_grammar {s : ScannerState} {q r : SurfPos} {n : Nat} {c : Char}
    (hc : ScannerSurfCorr s q) (hsep : GOpt (SSeparateLines n) q r)
    (hq : n≤q.col) (hf : s.inFlow=true) (hi : s.currentIndent < (n : Int))
    (hstop : SepStop r) (hhead : r.chars.head?=some c) :
    ∃ p, scanNextToken_preprocess s=.ok (some (p,c)) ∧ ScannerSurfCorr p r := by
  cases hsep with
  | none => exact final_preprocess_from_source hc (.inl ⟨hq,.nil _⟩) hf hi hstop hhead
  | some _ h =>
    cases h with
    | inline _ hsep => exact final_preprocess_from_source hc (.inl ⟨hq,whites_of_separateInLine hsep⟩) hf hi hstop hhead
    | commented _ _ hcom hpre =>
      have hne : r.chars≠[] := by intro he; simp [he] at hhead
      obtain ⟨ha,hna⟩ := prefix_nonempty_nonlf hpre hne hstop
      have hnorm := normalize_lines (raw_comments hcom ha) hna
      obtain ⟨w,hw,hcw,hk⟩ := normalized_loop hnorm (s.inputEnd-s.offset+1) hc hf hi (.inr hpre) hstop hhead
        (by have := fuel_of_corr hc; omega)
      have hsk : skipToContent s=.ok w := hw
      have hfw : w.inFlow=true := by
        unfold ScannerState.inFlow at *
        rw [skipToContent_preserves_flowLevel _ _ hsk]; exact hf
      have hpk := (peek_eq_head_of_corr hcw).trans hhead
      have hmore := peek_some_hasMore w c hpk
      have hm : w.hasMore=true := by simp [ScannerState.hasMore,hmore]
      let p := closeStaleExplicitKey (saveSimpleKey w)
      have hpeek : p.peek?=some c := by
        unfold p
        rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek,L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek]
        exact hpk
      have hcp : ScannerSurfCorr p r := L4YAML.Proofs.ScanStrictCoupling.closeStaleExplicitKey_corr _ _
        (L4YAML.Proofs.StructureCoupling.saveSimpleKey_corr _ _ hcw)
      refine ⟨p,?_,hcp⟩
      simp [scanNextToken_preprocess,bind,Except.bind,pure,Except.pure,hsk,hm,hfw,p,hpeek]

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarFlowLayout
open L4YAML.Tests.Guards.GrammarFlowLayoutNative
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere

/-- A stronger physical layout cut: the grammar cursor is the actual
scanner cursor, not merely equal after permissive separator erasure.
An additional borrowed-white case is needed for native plain scalars. -/
def ExactLayoutCut (i : String) (s : ScannerState) : Prop :=
  ∃ (n : Nat) (q f : SurfPos), s.currentIndent < (n : Int) ∧ n≤q.col ∧
    Path n q f ∧ q=surf i s ∧ skipSep q ≠ skipSep f

lemma ExactLayoutCut.erase {i : String} {s : ScannerState} (h : ExactLayoutCut i s) : LayoutCut i s := by
  obtain ⟨n,q,f,hi,hq,hp,he,hn⟩ := h
  exact ⟨n,q,f,hi,hq,hp,congrArg skipSep he,hn⟩

lemma skip_normal (b : Bool) (cs : List Char) (col : Nat) : SepStop (skip b cs col) := by
  induction cs generalizing b col with
  | nil => cases b <;> simp [skip,SepStop]
  | cons c cs ih =>
    cases b
    · simp only [skip]
      split
      · exact ih _ _
      · rename_i h1
        split
        · exact ih _ _
        · rename_i h2
          split
          · exact ih _ _
          · rename_i h3; exact ⟨h1,h2,h3⟩
    · simp only [skip]; split <;> exact ih _ _

/-- A nonterminal source flow span cannot be separator-only to end of input.
This proof consumes its original lexical constructors, not a lexical mirror. -/
lemma next_nonempty {n : Nat} {q f : SurfPos} (h : Path n q f) (hne : skipSep q ≠ skipSep f) :
    (skipSep q).chars ≠ [] := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | cons a b d he hr ih =>
    cases he with
    | sep h =>
      have he := sep_skip h
      rw [he] at hne ⊢
      exact ih hne
    | lit h hl =>
      cases h
      rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [skipSep,skip]
    | plain h =>
      have he := contentHead_sepStop (plain_contentHead h)
      rw [skipSep_stop he]
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf <;> simp
    | dq h =>
      rw [skipSep_stop (contentHead_sepStop (dq_contentHead h))]
      cases h; rename_i hl ht hr; cases hl; simp
    | sq h =>
      rw [skipSep_stop (contentHead_sepStop (sq_contentHead h))]
      cases h; rename_i hl ht hr; cases hl; simp
    | tag h => obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip]
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip]
    | alias h => obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip]

/-- Full exact native preprocessing from the source layout cut, including
actual source comment and indentation proofs. No actual scan success is a
premise. -/
theorem exact_layout_preprocess {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (h : ExactLayoutCut i s) (hf : s.inFlow=true) :
    ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧
      ScannerSurfCorr p (skipSep (surf i s)) ∧ c≠'#' := by
  obtain ⟨n,q,f,hi,hq,hPath,he,hne⟩ := h
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  have hc : ScannerSurfCorr s q := by rw [he,surf_of_corr (prefix_input path) hsp]; exact hsp
  have hsep := flow_real_separation hPath hq hne
  have hstop : SepStop (skipSep q) := skip_normal false q.chars q.col
  have hn := next_nonempty hPath hne
  obtain ⟨c,hhead⟩ : ∃ c, (skipSep q).chars.head?=some c := by
    cases hh : (skipSep q).chars with
    | nil => exact False.elim (hn hh)
    | cons c r => exact ⟨c,rfl⟩
  obtain ⟨p,hp,hcorr⟩ := flow_preprocess_from_grammar hc hsep hq hf hi hstop hhead
  have hh : c ≠ '#' := by
    generalize hR : skipSep q=R at hhead hstop
    obtain ⟨cs,col⟩ := R
    cases cs with
    | nil => simp at hhead
    | cons d ds => simp at hhead; subst d; exact hstop.2.2
  exact ⟨p,c,hp,he ▸ hcorr,hh⟩

theorem init_exact_layout_open {i : String} {s p t : ScannerState} {c close : Char}
    {n : Nat} {q r z f : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (step : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hopen : GLit c q r) (hclose : GLit close z f)
    (hpair : (c='[' ∧ close=']') ∨ (c='{' ∧ close='}'))
    (hr : n≤r.col) (hPath : Path n r z) (hi : p.currentIndent < (n : Int)) :
    ExactLayoutCut i t := by
  have hcorr : ScannerSurfCorr (adOf p) q := by unfold adOf; split <;> exact ⟨hc.1,hc.2,hc.3,hc.4,hc.5,hc.6⟩
  have hbracket : c='[' ∨ c=']' ∨ c='{' ∨ c='}' := by rcases hpair with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  have hdispatch := native_bracket_dispatch step hp hbracket
  have had : (adOf p).currentIndent=p.currentIndent := by unfold adOf; split <;> rfl
  have hresult : ScannerSurfCorr t r ∧ t.currentIndent=p.currentIndent := by
    rcases hpair with ⟨rfl,_⟩|⟨rfl,_⟩
    · have hh := replay_bracket (.openSeq hopen) hcorr (rfl : agrees (adOf p) (adOf p).flowStack.toList.reverse) hdispatch
      have he := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hdispatch
      simp [bind,Except.bind,pure,Except.pure] at he
      subst t
      refine ⟨hh.1,?_⟩
      unfold ScannerState.currentIndent
      rw [L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_preserves_indents]
      exact had
    · have hh := replay_bracket (.openMap hopen) hcorr (rfl : agrees (adOf p) (adOf p).flowStack.toList.reverse) hdispatch
      have he := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hdispatch
      simp [bind,Except.bind,pure,Except.pure] at he
      subst t
      refine ⟨hh.1,?_⟩
      unfold ScannerState.currentIndent
      rw [L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_preserves_indents]
      exact had
  have hc' : close=']' ∨ close='}' := by rcases hpair with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
  refine ⟨n,r,f,hresult.2 ▸ hi,hr,append hPath (atom (.lit hclose (by rcases hc' with rfl|rfl <;> decide))),?_,path_before_close hPath hclose hc'⟩
  rw [surf_of_corr (prefix_input (.step path step)) hresult.1]

open L4YAML.Proofs.Serialization.TraceOf (TFlowSequence TFlowMapping)
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)

/-- For a one-line implicit block key, the grammar's zero indent parameter
is a context distinction, not a physical restriction. Lift the entire
original flow key to just above its native enclosing floor. -/
theorem exact_key_sequence_layout {i : String} {s p t : ScannerState} {q f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'[')))
    (step : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hf : p.inFlow=false) (h : TFlowSequence 0 .blockKey q f ev) : ExactLayoutCut i t := by
  obtain ⟨r,z,ho,hPath,he⟩ := key_sequence_open h
  have hB := bundle_of_prefix path
  have hfloor := L4YAML.Proofs.ColFloor.preprocessFloor hB.cf hB.base p '[' hp hf
  have hcol := hc.2
  have hr : q.col+1≤r.col := by cases ho; simp
  exact init_exact_layout_open path hp step hc ho he (Or.inl ⟨rfl,rfl⟩) hr hPath (by omega)

theorem exact_key_mapping_layout {i : String} {s p t : ScannerState} {q f : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'{')))
    (step : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hf : p.inFlow=false) (h : TFlowMapping 0 .blockKey q f ev) : ExactLayoutCut i t := by
  obtain ⟨r,z,ho,hPath,he⟩ := key_mapping_open h
  have hB := bundle_of_prefix path
  have hfloor := L4YAML.Proofs.ColFloor.preprocessFloor hB.cf hB.base p '{' hp hf
  have hcol := hc.2
  have hr : q.col+1≤r.col := by cases ho; simp
  exact init_exact_layout_open path hp step hc ho he (Or.inr ⟨rfl,rfl⟩) hr hPath (by omega)


/-- The whole native flow indicator step, including its own source-derived
preprocessing and floor, is constructed at an exact original lexical cut. -/
theorem exact_layout_indicator {i : String} {s : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hOwn : OwnedCut i s) (hLayout : ExactLayoutCut i s)
    (hf : s.inFlow=true) (hhead : (skipSep (surf i s)).chars.head?=some c)
    (hclass : SourceIndicator s (skipSep (surf i s)) c) :
    ∃ t, Recipe s (some t) ∧ OwnedCut i t := by
  obtain ⟨p,d,hp,hcorr,_⟩ := exact_layout_preprocess path hLayout hf
  have hd := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p d hp
  have he : c=d := Option.some.inj (hhead.symm.trans ((peek_eq_head_of_corr hcorr).symm.trans hd))
  subst d
  have hkind : Indicator s p c := by
    rcases hclass with hc | ⟨rfl,hcol⟩ | ⟨rfl,hq⟩
    · exact .inl hc
    · refine .inr (.inl ⟨rfl,?_⟩)
      rcases hcol with h | h
      · exact .inl (by unfold L4YAML.Tests.Guards.GrammarAlignedEntryPhase.SourceColonFollower at h; rwa [peekAt_of_corr hcorr])
      · exact .inr h
    · exact .inr (.inr ⟨rfl,by rwa [peekAt_of_corr hcorr]⟩)
  obtain ⟨t,hr,_,ho⟩ := accept_indicators_from_layout path hOwn (ExactLayoutCut.erase hLayout) hf hp hkind
  exact ⟨t,hr,ho⟩

#print axioms exact_layout_indicator
#print axioms exact_key_sequence_layout
#print axioms exact_key_mapping_layout
#print axioms exact_layout_preprocess
#print axioms flow_preprocess_from_grammar
#print axioms normalize_lines
#print axioms raw_comments
#print axioms normalized_loop
#print axioms native_line_step
#print axioms comment_from_source
#print axioms ws_before_comment_or_break
end L4YAML.Tests.Guards.GrammarFlowCommentNative
