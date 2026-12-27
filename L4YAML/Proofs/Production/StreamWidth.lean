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

end Property
end StreamWidth
end Blanket
