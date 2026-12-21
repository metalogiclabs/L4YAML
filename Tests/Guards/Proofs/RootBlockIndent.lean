module

public import L4YAML.Proofs.Serialization.TraceOf.UniqueStream
public import L4YAML.Proofs.Serialization.TraceOf.BlockScalarStop
public import L4YAML.Proofs.Production.Acceptance.BlockScalar

/-! Item 808 subsumes the root indentation test. A complete stream starting with a
scalar indicator must use a scalar node at that position. No document determinism
hypothesis is needed. The scanner implication is independent of trace completeness. -/
@[expose] public section
namespace L4YAML.Proofs.Serialization.TraceOf.RootTab
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ScalarCoupling
open L4YAML.Proofs.ScalarProduction L4YAML.Grammar L4YAML.Proofs.Acceptance

def RootBlockIndent (input : String) : Prop :=
  ∀ {a b body line tab : SurfPos} {chomp : ChompStyle} {d k : Nat},
    (GLit '|' ⟨input.toList, 0⟩ a ∨ GLit '>' ⟨input.toList, 0⟩ a) →
    HeaderIndicatorsOk chomp (some d) a b → HeaderTailOk b body →
    GStar (BlockLineOk (d - 1)) body line →
    SIndent k line tab → tab.chars.head? = some '\t' → d ≤ k + 1
private lemma tab_stop {n k : Nat} {line tab : SurfPos}
    (hind : SIndent k line tab) (ht : tab.chars.head? = some '\t') (hk : k < n)
    {body : SurfPos} (lines : GStar (BlockLineOk n) body line) :
    ∀ (sc : ScannerState) (raw : String) (fuel ie : Nat),
      ScannerSurfCorr sc body → sc.inputEnd = ie → body.chars.length < fuel →
      blockScalarTabStop (collectBlockScalarLoop sc raw fuel n ie).2 = true := by
  induction lines with
  | nil s =>
    intro sc raw fuel ie hc _ hf
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨sc', he, hc', _⟩ := consumeExactSpaces_short hind n sc hk hc (by rw [ht]; decide)
      have hp := (L4YAML.Proofs.LandingTab.skipSpaces_lands_at_tab hc hind ht).1
      have hpk : sc'.peek? = some '\t' := by
        obtain ⟨xs, col⟩ := tab
        cases xs <;> simp at ht
        subst_vars
        exact (peek_of_corr hc').1
      have hs : blockScalarTabStop sc = true := by simp [blockScalarTabStop, hp]
      rw [collectBlockScalarLoop]
      split
      · exact hs
      · simp [he, hpk, show isLineBreakBool '\t' = false from rfl, hk, hs]
  | cons s m t step _ ih =>
    intro sc raw fuel ie hc hie hf
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨sc', raw', hc', hk', he⟩ :=
        collectBlockScalarLoop_line_step sc step hc raw f ie hie
      have := step.length_lt
      rw [he]
      exact ih hind sc' raw' f ie hc' (hk'.2.1.trans hie) (by omega)

private lemma header {a b : SurfPos} {ch d} (hi : HeaderIndicatorsOk ch (some d) a b) :
    blockHeaderDigit false none 2 a.chars = some d ∧ afterLine a = afterLine b := by
  have tail (r : List Char) (n : Nat) : blockHeaderDigit false (some n) 1 r = some n := by
    cases r <;> simp [blockHeaderDigit] <;> grind
  have chomp {c x y} (h : ChompOk c x y) : afterLine x = afterLine y := by
    cases h
    · rfl
    · exact afterLine_step (by decide)
    · exact afterLine_step (by decide)
  cases hi with
  | indentFirst _ _ ind cm =>
    cases ind with
    | digit g r col h1 h9 =>
      obtain ⟨hd, hz, hm, hp, hn, hr⟩ := digit_facts h1 h9
      refine ⟨?_, (afterLine_step (c := g) (by cases h : isLineBreakBool g with | false => rfl | true => exact ((lineBreak_cases h).elim hn hr).elim)).trans (chomp cm)⟩
      simp [blockHeaderDigit, hd, hz, hm, hp]
      all_goals exact tail _ _
  | chompFirst _ _ cm ind =>
    cases ind with
    | digit g r col h1 h9 =>
      obtain ⟨hd, hz, hm, hp, hn, hr⟩ := digit_facts h1 h9
      refine ⟨?_, (chomp cm).trans (afterLine_step (by cases h : isLineBreakBool g with | false => rfl | true => exact ((lineBreak_cases h).elim hn hr).elim))⟩
      cases cm <;> simp [blockHeaderDigit, hd, hz, hm, hp]
      all_goals exact tail _ _

private lemma stop_guard {input : String} {p : SurfPos}
    (ok : blockScalarStop 0 ⟨input.toList, 0⟩ = some p) : RootBlockIndent input := by
  intro a b body line tab chomp d k mark hi ht lines hs hp
  apply Classical.byContradiction
  intro hk
  let sc := ScannerState.mk' input
  have hc := initial_corr input input.toList (chars_from_zero_toList input)
  have ha : ScannerSurfCorr sc.advance a := by
    generalize input.toList = xs at mark hc
    rcases mark with h | h <;> cases h <;> exact advance_corr hc (by decide) (by decide)
  obtain ⟨s₁, hhd, hc₁, hk₁⟩ := parseBlockHeaderLoop_accepts sc.advance ha hi ht.head
  obtain ⟨s₂, hnl, hc₂, hk₂⟩ := blockHeaderTail_accepts s₁ hc₁ ht
  obtain ⟨di, hhdr⟩ := header hi
  obtain ⟨sw, hw, hcw⟩ := skipWhitespace_corr s₁ _ hc₁
  obtain ⟨sm, hm, hcm⟩ := scanBlockScalarSkipComment_prod _ sw hcw
  have h := consumeHeaderNewline_exact hcm hnl
  rw [← afterLine_comment hm, ← afterLine_white hw, ← hhdr] at h
  have he := ScannerSurfCorr_unique h hc₂
  have htstop : BlockScalarStopAt (blockLoopStop (d-1) body.chars body.col) := by
    rw [← he]
    generalize input.toList = xs at mark ok
    rcases mark with m | m <;> cases m <;>
      simp only [blockScalarStop, di, Nat.zero_add, Option.bind_some] at ok <;>
      split at ok <;> simp_all only [reduceCtorEq]
  let fuel := s₂.inputEnd - s₂.offset + 1
  have bad := tab_stop hs hp (by omega) lines s₂ "" fuel s₂.inputEnd hc₂ rfl (fuel_of_corr hc₂)
  have cor := collectBlockScalarLoop_exact s₂ body.chars body.col "" fuel (d-1) s₂.inputEnd hc₂ (by exact Nat.le_refl _) (Nat.le_refl _)
  have peek := peek_eq_head (skipSpaces_exact cor)
  unfold blockScalarTabStop at bad
  rw [peek, beq_iff_eq] at bad
  unfold BlockScalarStopAt at htstop
  exact (show ∀ a : Option Char, a = some '\t' → a.all (fun c => c != '\t' && !isLineBreakBool c) = true → False from by intro a e; rw [e]; decide) _ bad htstop

private lemma node_stop {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TBlockNode 0 c s m ev) (bar : Hd BarP (skipSep s)) :
    skipSep s = skipSep m ∨ ∃ p, blockScalarStop 0 (skipSep s) = some p := by
  have noProp {n c' t e} (p : TCNsProperties n c' (skipSep s) t e) : False :=
    (props_hd p).clash bar fun _ _ => prop_bar
  have scalar {a b e} (sep : SSeparate 0 c s a)
      (opt : TOpt (TSeq (TCNsProperties 0 c) (Lift (SSeparate 0 c))) a b e)
      (hd : Hd BarP b) (st : ∃ p, blockScalarStop 0 b = some p) :
      ∃ p, blockScalarStop 0 (skipSep s) = some p := by
    rcases optPropsSep_cases opt with ⟨rfl, _⟩ | ⟨_, hp, _⟩
    · rwa [← sep_det sep (nsP_sepStop (hd.mono fun _ _ => barP_ns))]
    · have eq := sep_det sep (nsP_sepStop ((props_hd hp).mono fun _ _ => propP_ns))
      subst eq
      exact (noProp hp).elim
  have entries {a b x e k} (opt : TOpt (TSeq (Lift (SSeparate 0 c)) (TCNsProperties 0 c)) s a e)
      (com : SSLComments a b) (ind : SIndent k b x) (ns : Hd NsP x) : x = skipSep s := by
    rcases optSepProps_cases opt with ⟨rfl, _⟩ | ⟨_, p⟩
    · exact (indent_land (sslComments_end com) ind ns).2.1.trans (sslComments_skip com).symm
    · exact (noProp p).elim
  cases h with
  | blockLiteral _ _ _ _ _ _ _ sep opt _ lit st =>
    obtain ⟨p, hp, _⟩ := st
    exact .inr (scalar sep opt (scl_head (.inl lit)) ⟨p,hp⟩)
  | blockFolded _ _ _ _ _ _ _ sep opt _ fold st =>
    obtain ⟨p, hp, _⟩ := st
    exact .inr (scalar sep opt (scl_head (.inr fold)) ⟨p,hp⟩)
  | blockSeq _ _ _ _ _ _ _ _ _ opt com seq =>
    obtain ⟨x, ind, hd⟩ := seqEntries_first seq
    rw [entries opt com ind (hd.mono fun _ _ => indP_ns ⟨by decide, by decide⟩)] at hd
    exact (bar.clash hd fun _ _ => bar_dash).elim
  | blockMap _ _ _ _ _ _ _ _ _ opt com mp =>
    obtain ⟨x, _, _, ind, en⟩ := mapEntries_first mp
    have hd := mapEntry_head en
    rw [entries opt com ind (hd.mono fun _ _ => mapP_ns)] at hd
    exact (bar.clash hd fun _ _ => bar_map).elim
  | flowInBlock _ _ _ _ _ _ _ sep _ hn _ =>
    have hd := flowNode_head hn
    rw [sep_det sep (nsP_sepStop (hd.mono fun _ _ => flowP_ns))] at hd
    exact (bar.clash hd fun _ _ b f => bar_map b (.inl f)).elim
  | emptyNode _ _ _ _ hc => exact .inl (sslComments_skip hc)

private lemma chain_stop {b : Bool} {s f : SurfPos} {ev : List Event}
    (h : Chain b s f ev) (hf : f.chars = []) (bar : Hd BarP (skipSep s)) :
    ∃ p, blockScalarStop 0 (skipSep s) = some p := by
  induction h with
  | nil b s =>
    obtain ⟨xs, col⟩ := s
    simp only at hf
    subst xs
    exact (bar.ne_nil rfl).elim
  | skip _ _ _ _ _ hc _ ih =>
    rw [slComment_skip hc] at bar ⊢
    exact ih hf bar
  | suffix _ _ _ _ _ _ hs =>
    rw [(follow_self (suffix_hd hs).1).1] at bar
    exact (bar.clash (suffix_hd hs).2 (by rintro _ _ (rfl|rfl) h <;> cases h)).elim
  | explicit _ _ _ _ _ _ he =>
    rw [(follow_self (explicit_hd he).1).1] at bar
    exact (bar.clash (explicit_hd he).2 (by rintro _ _ (rfl|rfl) h <;> cases h)).elim
  | doc _ _ _ _ _ hd _ ih =>
    cases hd with
    | explicit _ _ _ he =>
      rw [(follow_self (explicit_hd he).1).1] at bar
      exact (bar.clash (explicit_hd he).2 (by rintro _ _ (rfl|rfl) h <;> cases h)).elim
    | directive _ _ _ hd =>
      rw [pct_dash_stop ((dirDoc_hd hd).mono fun _ _ => Or.inl)] at bar
      exact (bar.clash (dirDoc_hd hd) (by rintro _ _ (rfl|rfl) h <;> cases h)).elim
    | bare _ _ _ hb =>
      cases hb with
      | mk _ _ _ hn _ =>
        rcases node_stop hn bar with eq | ok
        · rw [eq] at bar ⊢
          exact ih hf bar
        · exact ok

lemma stop_of_trace {input : String} {ev : List Event} (h : TraceOf input ev)
    (bar : Hd BarP ⟨input.toList, 0⟩) : ∃ p, blockScalarStop 0 ⟨input.toList, 0⟩ = some p := by
  obtain ⟨col, t⟩ := h
  obtain ⟨a, pre, step⟩ := stream_chain t
  have chain := step (.nil false _)
  generalize input.toList = xs at pre bar ⊢
  cases pre with
  | comments _ _ g =>
    have eq := (gstar_slComment_skip g).symm.trans (skipSep_stop (nsP_sepStop (bar.mono fun _ _ => barP_ns)))
    rw [← eq] at bar ⊢
    exact chain_stop chain rfl bar
  | bom => exact (bar.clash (Q := fun c _ => c = '\uFEFF') ⟨_,_,_,rfl,rfl⟩
      (by rintro _ _ (rfl|rfl) h <;> cases h)).elim
lemma trace_guard {input : String} {ev : List Event} (h : TraceOf input ev) :
    RootBlockIndent input := by
  intro x y body line tab ch d k mark
  have bar : Hd BarP ⟨input.toList, 0⟩ := by
    generalize input.toList = xs at mark ⊢
    rcases mark with m | m
    · cases m; exact ⟨_,_,_,rfl,.inl rfl⟩
    · cases m; exact ⟨_,_,_,rfl,.inr rfl⟩
  obtain ⟨p, hp⟩ := stop_of_trace h bar
  exact stop_guard hp mark

private lemma explicit_tab_refusal {sc : ScannerState} {start a b body line tab : SurfPos}
    {chomp : ChompStyle} {d k : Nat} (hc : ScannerSurfCorr sc start)
    (root : sc.currentIndent = -1) (mark : GLit '|' start a ∨ GLit '>' start a)
    (hi : HeaderIndicatorsOk chomp (some d) a b) (ht : HeaderTailOk b body)
    (lines : GStar (BlockLineOk (d - 1)) body line) (hs : SIndent k line tab)
    (hp : tab.chars.head? = some '\t') (hk : k < d - 1) :
    ∃ e, scanBlockScalar sc = .error e := by
  have ha : ScannerSurfCorr sc.advance a := by
    rcases mark with h | h <;> cases h <;> exact advance_corr hc (by decide) (by decide)
  obtain ⟨sc₁, hhd, hc₁, hk₁⟩ := parseBlockHeaderLoop_accepts sc.advance ha hi ht.head
  obtain ⟨sc₂, hnl, hc₂, hk₂⟩ := blockHeaderTail_accepts sc₁ hc₁ ht
  have hie : sc₂.inputEnd = sc.inputEnd := by rw [hk₂.2.1, hk₁.2.1, (keeps_advance sc).2.1]
  have stop := tab_stop hs hp hk lines sc₂ "" (sc.inputEnd - sc₂.offset + 1)
    sc.inputEnd hc₂ hie (by rw [← hie]; exact fuel_of_corr hc₂)
  have hd : (max 0 (sc.currentIndent + (d : Int))).toNat = d - 1 := by omega
  unfold scanBlockScalar
  simp only [hhd, hnl]
  unfold scanBlockScalarBody
  simp only [hd, stop, ite_true]
  exact ⟨_, rfl⟩


private def startState (input : String) := (ScannerState.mk' input).emit .streamStart

private def readyState (input : String) : ScannerState :=
  let s := saveSimpleKey { startState input with needIndentCheck := false }
  { s with allowDirectives := false, documentEverStarted := true }

private lemma root_step {input : String} {c : Char} (mark : c = '|' ∨ c = '>')
    (hp : (startState input).peek? = some c) (hm : (startState input).offset < (startState input).inputEnd)
    {e : ScanError} (he : scanBlockScalar (readyState input) = .error e) :
    ∃ err, scanNextToken (startState input) = .error err := by
  let s := startState input
  let q := saveSimpleKey { s with needIndentCheck := false }
  have hsp : skipSpaces s = s := by
    unfold skipSpaces
    cases s.inputEnd - s.offset with
    | zero => simp [skipSpacesLoop]
    | succ f => rcases mark with rfl | rfl <;> simp only [skipSpacesLoop, show s.peek? = _ from hp] <;> rfl
  have hw : skipToContentWs s = .ok s := by
    unfold skipToContentWs
    rw [ite_eq_left (show s.needIndentCheck = true from rfl)]
    simp only [hsp]
    rcases mark with rfl | rfl <;> rw [show s.peek? = _ from hp] <;> rfl
  have hskip : skipToContent s = .ok s := by
    unfold skipToContent
    rw [skipToContentLoop, hw]
    have hcom : skipToContentComment s = s := by
      unfold skipToContentComment
      rw [show s.peek? = _ from hp]
      rcases mark with rfl | rfl <;> rfl
    simp only [hcom, show s.peek? = _ from hp]
    rcases mark with rfl | rfl <;> rfl
  have hq : q.peek? = some c := hp
  have hpre : scanNextToken_preprocess s = .ok (some (q,c)) := by
    unfold scanNextToken_preprocess
    rw [hskip]
    change (if !s.hasMore then _ else _) = _
    rw [ite_eq_right (by simp [ScannerState.hasMore, show s.offset < s.inputEnd from hm])]
    have hu : unwindIndents s s.col = s := by
      unfold unwindIndents; rw [show s.indents.size = 1 from rfl, unwindIndentsLoop]; rfl
    simp only [show s.inFlow = false from rfl, show s.needIndentCheck = true from rfl, hu, Bool.not_false, Bool.and_self, ite_true]
    change (match q.peek? with | none => (pure none : Except ScanError (Option (ScannerState × Char))) | some z => pure (some (q,z))) = _
    rw [hq]
    rfl
  have hst : scanNextToken_dispatchStructural q c = .ok none := by
    have hz : q.peekAt? 0 = some c := hq
    rcases mark with rfl | rfl <;>
      simp only [scanNextToken_dispatchStructural, atDocumentStart, atDocumentEnd, hz] <;> rfl
  have hcontent : scanNextToken_dispatchContent (readyState input) c = .error e := by
    rcases mark with rfl | rfl <;>
      simp [scanNextToken_dispatchContent, show (readyState input).inFlow = false from rfl, he]
  unfold scanNextToken
  rw [show scanNextToken_preprocess (startState input) = _ from hpre]
  simp only [bind, Except.bind, hst]
  have flow : scanNextToken_dispatchFlowIndicators (readyState input) c = .ok none := by
    rcases mark with rfl | rfl <;> rfl
  have block : scanNextToken_dispatchBlockIndicators (readyState input) c = .ok none := by
    rcases mark with rfl | rfl <;> rfl
  simp only [show q.allowDirectives = true from rfl, ite_true]
  generalize scanNextToken_checkDanglingNode (startState input) q = r
  cases r with
  | error e => exact ⟨e, rfl⟩
  | ok =>
    simp only
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · rw [show scanNextToken_dispatchFlowIndicators
            { q with allowDirectives := false, documentEverStarted := true } c = _ from flow]
          simp only
          rw [show scanNextToken_dispatchBlockIndicators
            { q with allowDirectives := false, documentEverStarted := true } c = _ from block]
          simp only
          split
          · exact ⟨_, rfl⟩
          · rw [show scanNextToken_dispatchContent
              { q with allowDirectives := false, documentEverStarted := true } c = _ from hcontent]
            exact ⟨_, rfl⟩
/-- A successful scan preserves every old derivation at this input. -/
lemma rootBlockIndent_of_scan {input : String} {tokens : Array (Positioned YamlToken)}
    (ok : scan input = .ok tokens) : RootBlockIndent input := by
  intro a b body line tab chomp d k mark hi ht lines hs hp
  apply Classical.byContradiction
  intro hk
  have hc := initial_corr input input.toList (chars_from_zero_toList input)
  have hr : ScannerSurfCorr (readyState input) ⟨input.toList,0⟩ :=
    ⟨hc.chars_from, hc.col_eq, hc.end_eq, hc.input_prefix, hc.indent_cols_nonneg, hc.line_col⟩
  obtain ⟨e, he⟩ := explicit_tab_refusal hr rfl mark hi ht lines hs hp (by omega)
  obtain ⟨c, hm, hpk, hmore⟩ : ∃ c, (c = '|' ∨ c = '>') ∧
      (startState input).peek? = some c ∧ (startState input).offset < (startState input).inputEnd := by
    generalize input.toList = xs at mark hc
    rcases mark with m | m
    · cases m; exact ⟨'|', .inl rfl, peek_of_corr (sc := ScannerState.mk' input) hc⟩
    · cases m; exact ⟨'>', .inr rfl, peek_of_corr (sc := ScannerState.mk' input) hc⟩
  obtain ⟨_, step⟩ := root_step hm hpk hmore he
  unfold scan at ok
  change scanLoop (match (startState input).peek? with
    | some '\uFEFF' => (startState input).consumeBOM | _ => startState input) _ = _ at ok
  rw [hpk] at ok
  rcases hm with rfl | rfl <;>
    change scanLoop (startState input) _ = _ at ok <;>
    rw [Nat.add_mul, Nat.one_mul, scanLoop, step] at ok <;> cases ok


/-- Adding #656's guard to #674 changes no event list, even on inputs the scanner rejects. -/
lemma redundant (i : String) (ev : List Event) :
    TraceOf i ev ↔ RootBlockIndent i ∧ TraceOf i ev :=
  ⟨fun h => ⟨trace_guard h, h⟩, And.right⟩

lemma outside {i : String} (bad : ¬ RootBlockIndent i) : ¬ ∃ ev, TraceOf i ev :=
  fun ⟨_, t⟩ => bad (trace_guard t)

lemma witness : ¬ ∃ ev, TraceOf "|2\n\t" ev := by
  apply outside
  intro h
  have := h (d := 2) (k := 0) (chomp := .clip)
    (.inl (.mk ['2','\n','\t'] 0))
    (.indentFirst _ _ _ _ _ (.digit '2' _ _ (by decide) (by decide)) (.clip _))
    (.break_ _ _ _ (.nil _) (.lf _ _)) (.nil _) (.zero _) rfl
  omega

/-- The converse at the guard level fails. Item 794's automatic indentation
example satisfies the explicit guard but item 808 eliminates every trace. -/
private lemma autoHeader {input : String} {c : Char} {rest : List Char}
    (h : input.toList = c :: '\n' :: rest) : RootBlockIndent input := by
  intro a b body line tab chomp d k mark hi
  rw [h] at mark
  have noDigit : ∀ {s : SurfPos}, L4YAML.Proofs.Acceptance.IndentOk (some d)
      ⟨'\n' :: rest, 1⟩ s → False := by
    intro s hd
    cases hd with
    | digit _ _ _ lo _ => exact (by decide : ¬ ('1' ≤ '\n')) lo
  have atBreak : a = ⟨'\n' :: rest, 1⟩ := by
    rcases mark with hm | hm <;> cases hm <;> rfl
  subst a
  cases hi with
  | indentFirst =>
    rename_i hd _
    exact (noDigit hd).elim
  | chompFirst =>
    rename_i hc hd
    cases hc
    exact (noDigit hd).elim

lemma strict : RootBlockIndent "|\n \nx" ∧ ¬ ∃ ev, TraceOf "|\n \nx" ev := by
  refine ⟨autoHeader (c := '|') (rest := [' ', '\n', 'x']) (by decide), ?_⟩
  rintro ⟨ev, t⟩
  obtain ⟨p, hp⟩ := stop_of_trace t ⟨'|', ['\n',' ','\n','x'], 0, rfl, .inl rfl⟩
  change none = some p at hp
  cases hp

end L4YAML.Proofs.Serialization.TraceOf.RootTab

end
