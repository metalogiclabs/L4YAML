module
public import L4YAML.Proofs.Foundation.SurfaceSpan

public import L4YAML.Scanner.SimpleKey
public import L4YAML.Surface.Node
public import L4YAML.Proofs.Coupling.CouplingBridge
@[expose] public section Blanket
open L4YAML.CharPredicates
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.CouplingBridge
namespace StreamWidth

/-- Source progress cannot exceed column progress on the saved line.
    A single cursor history suffices, even when the first column discounts a BOM. -/
def Tracks (k : SimpleKeyState) (a : SurfPos) (s : ScannerState) (p : SurfPos) : Prop :=
  k.pos.line = s.line → a.chars.length + k.pos.col ≤ p.chars.length + s.col

theorem save {s : ScannerState} {k : SimpleKeyState} {a : SurfPos}
    (col : k.pos.col = s.col) : Tracks k a s a := by
  intro _
  simp [col]

theorem step {s t : ScannerState} {k : SimpleKeyState} {a p q : SurfPos}
    (tr : Tracks k a s p) (floor : k.pos.line ≤ s.line)
    (mono : s.line ≤ t.line)
    (progress : s.line = t.line → p.chars.length + s.col ≤ q.chars.length + t.col) :
    Tracks k a t q := by
  intro same
  exact Nat.le_trans (tr (by omega)) (progress (by omega))

theorem validated {s : ScannerState}
    (ok : scanValueValidate s = .ok ())
    (live : s.simpleKey.possible = true)
    (ctx : s.inFlow = false ∨ s.isInFlowSequence = true ∧ s.explicitKeyLine = none) :
    s.simpleKey.pos.line = s.line ∧ s.col ≤ s.simpleKey.pos.col + 1024 := by
  apply Classical.byContradiction
  intro bad
  have hit : (s.simpleKey.possible && (!s.inFlow || (s.isInFlowSequence && s.explicitKeyLine.isNone))
      && (s.simpleKey.pos.line != s.line || s.col > s.simpleKey.pos.col + 1024)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
      bne_iff_ne, decide_eq_true_eq]
    exact ⟨⟨live, ctx⟩, by omega⟩
  unfold scanValueValidate at ok
  simp only [hit, ↓reduceIte] at ok
  contradiction

theorem atColon {s t : ScannerState} {a p : SurfPos}
    (ok : scanValue s = .ok t)
    (live : (scanValueClearKey s).simpleKey.possible = true)
    (ctx : (scanValueClearKey s).inFlow = false ∨
      (scanValueClearKey s).isInFlowSequence = true ∧ (scanValueClearKey s).explicitKeyLine = none)
    (tr : Tracks (scanValueClearKey s).simpleKey a (scanValueClearKey s) p) :
    ImplicitKeySpan a p := by
  unfold scanValue at ok
  simp only [bind, Except.bind] at ok
  split at ok
  · cases ok
  · rename_i u h
    cases u
    obtain ⟨line, col⟩ := validated h live ctx
    have := tr line
    unfold ImplicitKeySpan
    omega

/-- Exact boundary under the older, weaker independent endpoint inequalities.
    A one-column discrepancy can hide only a 1025-character key. -/
theorem exceptionalWidth (n saved cur : Nat)
    (weak : n + saved ≤ cur + 1) (accept : cur ≤ saved + 1024)
    (wrong : ¬ n ≤ 1024) :
    n = 1025 ∧ cur = saved + 1024 ∧ n + saved = cur + 1 := by omega

theorem white {a b : SurfPos} (w : GStar SSWhite a b) :
    a.chars.length + a.col = b.chars.length + b.col := by
  induction w with
  | nil => rfl
  | cons _ _ _ h _ ih =>
    rw [← ih]
    cases h <;> simp <;> omega

/-- The block handoff consumes the parked width, not a hypothesis about
    the final key. Separation may include arbitrarily many spaces and tabs. -/
theorem blockAtColon {s t : ScannerState} {a b p : SurfPos} {k : Nat}
    (ok : scanValue s = .ok t) (block : s.inFlow = false)
    (live : s.simpleKey.possible = true) (same : s.simpleKey.pos.line = s.line)
    (behind : s.simpleKey.pos.offset ≠ s.offset) (saved : s.simpleKey.pos.col = k)
    (corr : ScannerSurfCorr s p) (ws : GStar SSWhite b p)
    (park : a.chars.length + k ≤ b.chars.length + b.col) :
    ImplicitKeySpan a p := by
  have clear : scanValueClearKey s = s := by
    unfold scanValueClearKey
    split
    · rename_i ek h
      by_cases e : s.simpleKey.pos.line = ek
      · simp [same, ← e]
      · simp [behind, e]
    · rfl
  apply atColon ok
  · rw [clear]; exact live
  · rw [clear]; exact .inl block
  · rw [clear]
    intro _
    rw [saved, ← corr.col_eq, ← white ws]
    exact park
namespace Property
open L4YAML.Proofs.SurfaceSpan
def LineSpan (a b : SurfPos) : Prop :=
  ∃ pre, a.chars=pre++b.chars ∧ pre.all (fun ch => !isLineBreakBool ch)=true ∧ b.col=a.col+pre.length

lemma LineSpan.refl (a : SurfPos) : LineSpan a a := ⟨[],by simp,by simp,by simp⟩
lemma LineSpan.trans {a b d : SurfPos} (h : LineSpan a b) (h' : LineSpan b d) : LineSpan a d := by
  obtain ⟨p,hp,hn,hc⟩ := h
  obtain ⟨q,hq,hn',hc'⟩ := h'
  exact ⟨p++q,by rw [hp,hq,List.append_assoc],by simp [hn,hn'],by simp;omega⟩
lemma LineSpan.suffix {a b : SurfPos} (h : LineSpan a b) : b.chars <:+ a.chars := by
  obtain ⟨p,hp,_,_⟩ := h; exact ⟨p,hp.symm⟩

lemma literal {ch : Char} {a b : SurfPos} (h : GLit ch a b)
    (hn : isLineBreakBool ch=false) : LineSpan a b := by
  cases h; exact ⟨[ch],rfl,by simp [hn],rfl⟩
lemma gchar {P : Char → Prop} {a b : SurfPos} (h : GChar P a b)
    (hn : ∀ ch, P ch → ¬isLineBreakProp ch) : LineSpan a b := by
  cases h with
  | mk c _ _ hp => exact literal (.mk _ _) (Bool.eq_false_iff.mpr (fun he => hn c hp ((isLineBreak_iff _).mp he)))

lemma star {P : SurfPos → SurfPos → Prop} {a b : SurfPos}
    (h : GStar P a b) (H : ∀ a b, P a b → LineSpan a b) : LineSpan a b := by
  induction h with
  | nil => exact .refl _
  | cons _ _ _ h1 _ ih => exact (H _ _ h1).trans ih
lemma plus {P : SurfPos → SurfPos → Prop} {a b : SurfPos}
    (h : GPlus P a b) (H : ∀ a b, P a b → LineSpan a b) : LineSpan a b := by
  cases h with | mk _ _ h1 h2 => exact (H _ _ h1).trans (star h2 H)
lemma opt {P : SurfPos → SurfPos → Prop} {a b : SurfPos}
    (h : GOpt P a b) (H : ∀ a b, P a b → LineSpan a b) : LineSpan a b := by
  cases h with | none => exact .refl _ | some _ h => exact H _ _ h

lemma white {a b : SurfPos} (h : SSWhite a b) : LineSpan a b := by
  cases h <;> first | exact literal (.mk _ _) rfl
lemma inline {a b : SurfPos} (h : SSeparateInLine a b) : LineSpan a b := by
  cases h with
  | startOfLine => exact .refl _
  | whites _ _ hw => exact plus hw (fun _ _ => white)
lemma word_nb {ch : Char} (h : isWordCharProp ch) : ¬isLineBreakProp ch := by
  intro he
  rcases he with h1|h1
  · have : ch='\n' := by simpa [isLineFeedProp] using h1
    subst ch
    exact absurd h (by decide)
  · have : ch='\r' := by simpa [isCarriageReturnProp] using h1
    subst ch
    exact absurd h (by decide)
lemma uri_nb {ch : Char} (h : isUriCharProp ch) : ¬isLineBreakProp ch := by
  intro he
  rcases he with h1|h1
  · have : ch='\n' := by simpa [isLineFeedProp] using h1
    subst ch
    exact absurd h (by decide)
  · have : ch='\r' := by simpa [isCarriageReturnProp] using h1
    subst ch
    exact absurd h (by decide)
lemma tag_nb {ch : Char} (h : isTagCharProp ch) : ¬isLineBreakProp ch := uri_nb h.1

lemma tag {a b : SurfPos} (h : SCNsTagProperty a b) : LineSpan a b := by
  cases h with
  | nonSpecific => exact literal (.mk _ _) rfl
  | verbatim _ _ _ _ _ h1 h2 h3 _ =>
    exact (literal (.mk _ _) rfl).trans ((literal h1 rfl).trans
      ((plus h2 (fun _ _ h => gchar h (fun _ => uri_nb))).trans (literal h3 rfl)))
  | secondary _ _ _ hs _ _ =>
    have h : LineSpan ⟨'!'::'!'::‹List Char›,‹Nat›⟩ ⟨‹List Char›,‹Nat›+2⟩ := ⟨['!','!'],rfl,rfl,rfl⟩
    exact h.trans (star hs (fun _ _ h => gchar h (fun _ => tag_nb)))
  | named _ _ _ _ _ h1 h2 h3 _ _ =>
    exact (literal (.mk _ _) rfl).trans ((plus h1 (fun _ _ h => gchar h (fun _ => word_nb))).trans
      ((literal h2 rfl).trans (star h3 (fun _ _ h => gchar h (fun _ => tag_nb)))))
  | primary _ _ _ h1 _ _ =>
    exact (literal (.mk _ _) rfl).trans (plus h1 (fun _ _ h => gchar h (fun _ => tag_nb)))
lemma anchor {a b : SurfPos} (h : SCNsAnchorProperty a b) : LineSpan a b := by
  cases h with | mk _ _ _ hp _ =>
    exact (literal (.mk _ _) rfl).trans (plus hp (fun _ _ h => gchar h (fun _ he => he.1.1)))

def Path (a b : SurfPos) : Prop :=
  b.chars <:+ a.chars ∧ (¬ BreakBetween a b → ¬ atEnd b → LineSpan a b)

lemma path {a b : SurfPos} (h : LineSpan a b) : Path a b :=
  ⟨h.suffix, fun _ _ => h⟩

lemma Path.join {a b c : SurfPos} (x : Path a b) (y : Path b c) : Path a c := by
  refine ⟨y.1.trans x.1, fun br ne => ?_⟩
  have nb : ¬ atEnd b := by
    intro e
    obtain ⟨p,h⟩ := y.1
    rw [show b.chars = [] from e] at h
    exact ne (List.append_eq_nil_iff.mp h).2
  exact (x.2 (fun h => br (breakBetween_extend_right y.1 h)) nb).trans
    (y.2 (fun h => br (breakBetween_extend_left x.1 h)) ne)

lemma gap {a b : SurfPos} {n : Nat} (h : SSeparate n .flowIn a b) : Path a b := by
  refine ⟨sSeparate_suffix h, fun br ne => ?_⟩
  rcases separate_inline_or_breakOrEnd (.inr (.inr (.inr rfl))) h with i|bad
  · exact inline i
  · exact (bad.elim br ne).elim

lemma optGap {a b : SurfPos} {n : Nat} (h : GOpt (SSeparate n .flowIn) a b) : Path a b := by
  cases h with
  | none => exact path (.refl _)
  | some _ h => exact gap h

lemma width {a b t : SurfPos} {i : String} {k : SimpleKeyState} {s u : ScannerState}
    (x : Path a b) (lit : GLit ':' b t)
    (origin : ∃ pre, i.toList = pre ++ a.chars ∧ lineBreaks pre = k.pos.line ∧
      ¬ (pre.getLast? = some '\r' ∧ a.chars.head? = some '\n'))
    (saved : k.pos.col = a.col)
    (atLine : ∀ pre, i.toList = pre ++ b.chars → k.pos.line = lineBreaks pre)
    (corr : ScannerSurfCorr s b) (eq : s.simpleKey = k)
    (live : k.possible = true) (ek : s.explicitKeyLine = none)
    (seq : s.isInFlowSequence = true) (ok : scanValue s = .ok u) :
    ImplicitKeySpan a b := by
  have nb : ¬ BreakBetween a b := by
    rintro ⟨mid, hm, br⟩
    obtain ⟨pre,hp,hl,cr⟩ := origin
    unfold Span at hm
    rw [hm, ← List.append_assoc] at hp
    have split : ¬ (pre.getLast? = some '\r' ∧ mid.head? = some '\n') := by
      intro h
      apply cr
      rw [hm]
      cases mid with
      | nil => cases h.2
      | cons => exact h
    have lt := lineBreaks_lt_of_break pre mid br split
    have := atLine _ hp
    omega
  obtain ⟨mid,h,_,c⟩ := x.2 nb (by cases lit; simp [atEnd])
  have clear : scanValueClearKey s = s := by simp [scanValueClearKey, ek]
  apply atColon ok
  · rw [clear,eq]; exact live
  · rw [clear]; exact .inr ⟨seq,ek⟩
  · rw [clear,eq]
    intro _
    rw [h,List.length_append,saved,← corr.col_eq]
    omega


lemma parked {a b : SurfPos} {k : Nat} (h : SCNsProperties 0 .blockKey a b)
    (saved : k = a.col) : a.chars.length + k ≤ b.chars.length + b.col := by
  have span : LineSpan a b := by
    cases h with
    | tagFirst _ _ ht ho =>
      apply (tag ht).trans
      apply opt ho
      rintro _ _ ⟨_,_,hs,ha⟩
      exact (inline hs).trans (anchor ha)
    | anchorFirst _ _ ha ho =>
      apply (anchor ha).trans
      apply opt ho
      rintro _ _ ⟨_,_,hs,ht⟩
      exact (inline hs).trans (tag ht)
  obtain ⟨mid,hmid,_,hc⟩ := span
  rw [hmid,List.length_append]
  omega


def KeyCtx (c : YamlContext) : Prop := c=.blockKey ∨ c=.flowKey
lemma KeyCtx.child {c : YamlContext} (h : KeyCtx c) : KeyCtx (inFlowCtx c) := by
  rcases h with rfl|rfl <;> exact .inr rfl

lemma sep {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : KeyCtx c)
    (h : SSeparate n c a b) : LineSpan a b := by
  rcases hc with rfl|rfl <;> exact inline h
lemma optsep {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : KeyCtx c)
    (h : GOpt (SSeparate n c) a b) : LineSpan a b := opt h (fun _ _ => sep hc)

lemma plain_safe_nb {c : YamlContext} {ch : Char} (h : isNsPlainSafe c ch) : ¬ isLineBreakProp ch := by
  cases c <;> first | exact h.1 | exact h.1.1
lemma plain_first {c : YamlContext} {a b : SurfPos} (h : SNsPlainFirst c a b) : LineSpan a b := by
  cases h with
  | nonIndicator ch _ _ hn _ =>
    exact literal (.mk _ _) (Bool.eq_false_iff.mpr (fun he => plain_safe_nb hn ((isLineBreak_iff _).mp he)))
  | dashSafe | colonSafe | questionSafe => exact literal (.mk _ _) rfl
lemma plain_char {c : YamlContext} {a b : SurfPos} (h : SNsPlainChar c a b) : LineSpan a b := by
  cases h with
  | safe ch _ _ hn _ _ =>
    exact literal (.mk _ _) (Bool.eq_false_iff.mpr (fun he => plain_safe_nb hn ((isLineBreak_iff _).mp he)))
  | colonSafe => exact literal (.mk _ _) rfl
lemma plain_entry {c : YamlContext} {a b : SurfPos} (h : SNbNsPlainInLineEntry c a b) : LineSpan a b := by
  cases h with
  | hash _ hl => exact literal hl rfl
  | mk _ _ hw hp => exact (star hw (fun _ _ => white)).trans (plain_char hp)
lemma plain_one {c : YamlContext} {a b : SurfPos} (h : SNsPlainOneLine c a b) : LineSpan a b := by
  cases h with | mk _ _ h1 h2 => exact (plain_first h1).trans (star h2 (fun _ _ => plain_entry))
lemma plain {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : KeyCtx c)
    (h : SNsPlain n c a b) : LineSpan a b := by
  rcases hc with rfl|rfl <;> exact plain_one h

lemma hex_nb {ch : Char} (h : isNsHexDigit ch) : isLineBreakBool ch=false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  rcases (isLineBreak_iff _).mp hb with he|he
  · have : ch='\n' := by simpa [isLineFeedProp] using he
    subst ch
    exact absurd h (by unfold isNsHexDigit; decide)
  · have : ch='\r' := by simpa [isCarriageReturnProp] using he
    subst ch
    exact absurd h (by unfold isNsHexDigit; decide)
lemma named_nb {ch : Char} (h : L4YAML.Grammar.isNamedEscapeChar ch) : isLineBreakBool ch=false := by
  apply Bool.eq_false_iff.mpr; intro hb
  rcases (isLineBreak_iff _).mp hb with he|he
  · have : ch='\n' := by simpa [isLineFeedProp] using he
    subst ch
    exact absurd h (by decide)
  · have : ch='\r' := by simpa [isCarriageReturnProp] using he
    subst ch
    exact absurd h (by decide)
lemma json_nb {ch : Char} (h : isNbJsonProp ch) : isLineBreakBool ch=false :=
  Bool.eq_false_iff.mpr (fun he => not_lineBreak_of_nbJson h ((isLineBreak_iff _).mp he))

lemma double_char {a b : SurfPos} (h : SNbDoubleChar a b) : LineSpan a b := by
  cases h with
  | plain c _ _ hj _ _ => exact ⟨[c],rfl,by simp [json_nb hj],rfl⟩
  | escape c _ _ hv => exact ⟨['\\',c],rfl,by simp [named_nb hv] <;> decide,rfl⟩
  | hexEscape2 _ _ a b ha hb =>
    exact ⟨['\\','x',a,b],rfl,by simp [hex_nb ha,hex_nb hb] <;> decide,rfl⟩
  | hexEscape4 _ _ a b c d ha hb hc hd _ =>
    exact ⟨['\\','u',a,b,c,d],rfl,by simp [hex_nb ha,hex_nb hb,hex_nb hc,hex_nb hd] <;> decide,rfl⟩
  | hexEscape8 _ _ a b c d e f g j ha hb hc hd he hf hg hj _ =>
    exact ⟨['\\','U',a,b,c,d,e,f,g,j],rfl,
      by simp [hex_nb ha,hex_nb hb,hex_nb hc,hex_nb hd,hex_nb he,hex_nb hf,hex_nb hg,hex_nb hj] <;> decide,rfl⟩
lemma single_char {a b : SurfPos} (h : SNbSingleChar a b) : LineSpan a b := by
  cases h with
  | plain c _ _ hj _ => exact ⟨[c],rfl,by simp [json_nb hj],rfl⟩
  | escapedQuote => exact ⟨['\'','\''],rfl,rfl,rfl⟩
lemma single {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : KeyCtx c)
    (h : SCSingleQuoted n c a b) : LineSpan a b := by
  cases h with
  | mk _ _ _ h1 h2 h3 =>
    rcases hc with rfl|rfl <;> exact (literal h1 rfl).trans ((star h2 (fun _ _ => single_char)).trans (literal h3 rfl))
lemma double {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : KeyCtx c)
    (h : SCDoubleQuoted n c a b) : LineSpan a b := by
  cases h with
  | mk _ _ _ h1 h2 h3 =>
    rcases hc with rfl|rfl <;> exact (literal h1 rfl).trans ((star h2 (fun _ _ => double_char)).trans (literal h3 rfl))


lemma alias {a b : SurfPos} (h : SCNsAliasNode a b) : LineSpan a b := by
  cases h with | mk _ _ _ hp _ =>
    exact (literal (.mk _ _) rfl).trans (plus hp (fun _ _ h => gchar h (fun _ he => he.1.1)))

lemma props {n : Nat} {c : YamlContext} {a b : SurfPos}
    (hc : KeyCtx c) (h : SCNsProperties n c a b) : LineSpan a b := by
  cases h with
  | tagFirst _ _ ht ho =>
    apply (tag ht).trans
    apply opt ho
    rintro _ _ ⟨_,_,hs,ha⟩
    exact (sep hc hs).trans (anchor ha)
  | anchorFirst _ _ ha ho =>
    apply (anchor ha).trans
    apply opt ho
    rintro _ _ ⟨_,_,hs,ht⟩
    exact (sep hc hs).trans (tag ht)

mutual
lemma spanSFlowNode {n : Nat} {c : YamlContext} {a b : SurfPos} :
    SFlowNode n c a b → KeyCtx c → LineSpan a b
  | .alias _ _ _ _ h0, _hc => alias h0
  | .content _ _ _ _ h0, hc => spanSFlowContent h0 hc
  | .propsContent _ _ _ _ _ _ h0 h1 h2, hc => ((props hc h0).trans (sep hc h1)).trans (spanSFlowContent h2 hc)
  | .propsEmpty _ _ _ _ h0, hc => props hc h0
lemma spanSFlowContent {n : Nat} {c : YamlContext} {a b : SurfPos} :
    SFlowContent n c a b → KeyCtx c → LineSpan a b
  | .plain _ _ _ _ h0, hc => plain hc h0
  | .flowSeq _ _ _ _ h0, hc => spanSFlowSequence h0 hc
  | .flowMap _ _ _ _ h0, hc => spanSFlowMapping h0 hc
  | .singleQ _ _ _ _ h0, hc => single hc h0
  | .doubleQ _ _ _ _ h0, hc => double hc h0
lemma spanSCFlowJsonContent {n : Nat} {c : YamlContext} {a b : SurfPos} :
    SCFlowJsonContent n c a b → KeyCtx c → LineSpan a b
  | .flowSeq _ _ _ _ h0, hc => spanSFlowSequence h0 hc
  | .flowMap _ _ _ _ h0, hc => spanSFlowMapping h0 hc
  | .singleQ _ _ _ _ h0, hc => single hc h0
  | .doubleQ _ _ _ _ h0, hc => double hc h0
lemma spanSCFlowJsonNode {n : Nat} {c : YamlContext} {a b : SurfPos} :
    SCFlowJsonNode n c a b → KeyCtx c → LineSpan a b
  | .content _ _ _ _ h0, hc => spanSCFlowJsonContent h0 hc
  | .propsContent _ _ _ _ _ _ h0 h1 h2, hc => ((props hc h0).trans (sep hc h1)).trans (spanSCFlowJsonContent h2 hc)
lemma spanSFlowSequence {n : Nat} {c : YamlContext} {a b : SurfPos} :
    SFlowSequence n c a b → KeyCtx c → LineSpan a b
  | .empty _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (optsep hc h1)).trans (literal h2 rfl)
  | .nonempty _ _ _ _ _ _ _ h0 h1 h2 h3, hc => (((literal h0 rfl).trans (optsep hc h1)).trans (spanSFlowSeqEntries h2 hc.child)).trans (literal h3 rfl)
lemma spanSFlowSeqEntries {n : Nat} {c : YamlContext} {a b : SurfPos} :
    SFlowSeqEntries n c a b → KeyCtx c → LineSpan a b
  | .single _ _ _ _ _ h0 h1, hc => (spanSFlowSeqEntry h0 hc).trans (optsep hc h1)
  | .consMore _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((spanSFlowSeqEntry h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (optsep hc h3)).trans (spanSFlowSeqEntries h4 hc)
  | .consEnd _ _ _ _ _ _ _ h0 h1 h2 h3, hc => (((spanSFlowSeqEntry h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (optsep hc h3)
lemma spanSFlowSeqEntry {n : Nat} {c : YamlContext} {a b : SurfPos} :
    SFlowSeqEntry n c a b → KeyCtx c → LineSpan a b
  | .node _ _ _ _ h0, hc => spanSFlowNode h0 hc
  | .pairValue _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 h5, hc => ((((spanSFlowNode h0 hc).trans (optsep hc h1)).trans (literal h3 rfl)).trans (sep hc h4)).trans (spanSFlowNode h5 hc)
  | .pairEmpty _ _ _ _ _ _ h0 h1 _ h3, hc => ((spanSFlowNode h0 hc).trans (optsep hc h1)).trans (literal h3 rfl)
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 h5, hc => ((((spanSCFlowJsonNode h0 hc).trans (optsep hc h1)).trans (literal h3 rfl)).trans (optsep hc h4)).trans (spanSFlowNode h5 hc)
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hc => ((((((literal h0 rfl).trans (sep hc h1)).trans (spanSCFlowJsonNode h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)).trans (optsep hc h5)).trans (spanSFlowNode h6 hc)
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hc => ((((((literal h0 rfl).trans (sep hc h1)).trans (spanSFlowNode h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)).trans (sep hc h5)).trans (spanSFlowNode h6 hc)
  | .explicitPairEmpty _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((literal h0 rfl).trans (sep hc h1)).trans (spanSFlowNode h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)
  | .explicitPairKeyOnly _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (spanSFlowNode h2 hc)
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1, hc => (literal h0 rfl).trans (sep hc h1)
  | .emptyKeyValue _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (spanSFlowNode h2 hc)
  | .emptyKeyEmpty _ _ _ _ h0, _hc => literal h0 rfl
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((literal h0 rfl).trans (sep hc h1)).trans (literal h2 rfl)).trans (sep hc h3)).trans (spanSFlowNode h4 hc)
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (literal h2 rfl)
lemma spanSFlowMapping {n : Nat} {c : YamlContext} {a b : SurfPos} :
    SFlowMapping n c a b → KeyCtx c → LineSpan a b
  | .empty _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (optsep hc h1)).trans (literal h2 rfl)
  | .nonempty _ _ _ _ _ _ _ h0 h1 h2 h3, hc => (((literal h0 rfl).trans (optsep hc h1)).trans (spanSFlowMapEntries h2 hc.child)).trans (literal h3 rfl)
lemma spanSFlowMapEntries {n : Nat} {c : YamlContext} {a b : SurfPos} :
    SFlowMapEntries n c a b → KeyCtx c → LineSpan a b
  | .single _ _ _ _ _ h0 h1, hc => (spanSFlowMapEntry h0 hc).trans (optsep hc h1)
  | .consMore _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((spanSFlowMapEntry h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (optsep hc h3)).trans (spanSFlowMapEntries h4 hc)
  | .consEnd _ _ _ _ _ _ _ h0 h1 h2 h3, hc => (((spanSFlowMapEntry h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (optsep hc h3)
lemma spanSFlowMapEntry {n : Nat} {c : YamlContext} {a b : SurfPos} :
    SFlowMapEntry n c a b → KeyCtx c → LineSpan a b
  | .explicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hc => ((((((literal h0 rfl).trans (sep hc h1)).trans (spanSFlowNode h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)).trans (sep hc h5)).trans (spanSFlowNode h6 hc)
  | .explicitEmpty _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((literal h0 rfl).trans (sep hc h1)).trans (spanSFlowNode h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)
  | .explicitKeyOnly _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (spanSFlowNode h2 hc)
  | .implicitValue _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((spanSFlowNode h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (sep hc h3)).trans (spanSFlowNode h4 hc)
  | .implicitEmpty _ _ _ _ _ _ h0 h1 h2, hc => ((spanSFlowNode h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((spanSCFlowJsonNode h0 hc).trans (optsep hc h1)).trans (literal h2 rfl)).trans (optsep hc h3)).trans (spanSFlowNode h4 hc)
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hc => ((((((literal h0 rfl).trans (sep hc h1)).trans (spanSCFlowJsonNode h2 hc)).trans (optsep hc h3)).trans (literal h4 rfl)).trans (optsep hc h5)).trans (spanSFlowNode h6 hc)
  | .bareKey _ _ _ _ h0, hc => spanSFlowNode h0 hc
  | .emptyKeyValue _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (spanSFlowNode h2 hc)
  | .emptyKeyEmpty _ _ _ _ h0, _hc => literal h0 rfl
  | .explicitEmptyNodes _ _ _ _ _ h0 h1, hc => (literal h0 rfl).trans (sep hc h1)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hc => ((((literal h0 rfl).trans (sep hc h1)).trans (literal h2 rfl)).trans (sep hc h3)).trans (spanSFlowNode h4 hc)
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hc => ((literal h0 rfl).trans (sep hc h1)).trans (literal h2 rfl)
end
end Property
end StreamWidth
end Blanket
