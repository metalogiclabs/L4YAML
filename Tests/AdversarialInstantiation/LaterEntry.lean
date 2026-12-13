module

public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public meta import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.IndentStackCover (FrameLevel)
namespace LaterEntry
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000
deriving instance DecidableEq for Positioned, SimpleKeyState, IndentEntry, ScannerState, Except

/-! A finite route describes scanner observations only. It does not assume grammar
    evidence, equality of event streams, the saved-key guard, or a global trace gap.
    The index advances by the number of actual scanner steps in each branch. -/
public section

def run (s : String) : Nat → ScannerState
  | 0 => scanSeed s
  | i+1 => ((scanNextToken (run s i)).toOption.join).getD default

def prep (s : ScannerState) : ScannerState :=
  match scanNextToken_preprocess s with
  | .ok (some (p, _)) => p
  | _ => default

def origin (s : String) : SurfPos := ⟨s.toList, 0⟩

lemma seed (s : String) (lv : levelsOf (run s 0) = []) :
    TFrames0 (origin s) (run s 0) ∧ ScanBundle (run s 0) := by
  obtain ⟨_, t, _, b⟩ := scanSeed_depth0 s
  exact ⟨TFrames0.of_depth0 t lv b.base b.mono, b⟩

lemma push {sp : SurfPos} {sc p t : ScannerState} {k : Nat}
    (key : TKeyFrames0 sp sc) (bundle : ScanBundle sc)
    (fl : sc.flowLevel = 0) (col : sc.col ≠ 0)
    (pre : scanNextToken_preprocess sc = .ok (some (p, ':'))) (ic : IndicatorStep p t ':')
    (kl : p.simpleKey.pos.line = p.line) (behind : p.simpleKey.pos.offset ≠ p.offset)
    (hk : p.simpleKey.pos.col = k) (right : k < p.col)
    (lv : levelsOf t = FrameLevel.map k :: levelsOf sc) : ValueFrames sp t k := by
  subst k
  apply (keyColon_of_keyFramesOn_precise key fl bundle.akpi pre ic kl behind lv).resolve_right
  rintro ⟨hz | he, _⟩
  · exact col hz
  · omega

/-- Scanner facts only. All surface and frame conclusions are proved below. -/
def Content (s : String) (i : Nat) (c : Char) : Prop :=
  let x := run s i
  let y := run s (i+1)
  x.flowLevel = 0 ∧ scanNextToken_preprocess x = .ok (some (prep x, c)) ∧
    ContentStep (prep x) y c ∧ scanNextToken x = .ok (some y)

def Colon (s : String) (i k : Nat) : Prop :=
  let x := run s i
  let p := prep x
  let y := run s (i+1)
  x.flowLevel = 0 ∧ x.col ≠ 0 ∧ scanNextToken_preprocess x = .ok (some (p, ':')) ∧
    IndicatorStep p y ':' ∧ scanNextToken x = .ok (some y) ∧
    p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.offset ≠ p.offset ∧
    p.simpleKey.pos.col = k ∧ k < p.col

def Value (s : String) (i k : Nat) (c : Char) : Prop :=
  let x := run s i
  Content s i c ∧ (prep x).currentIndent < ((prep x).col : Int) ∧
    k < (prep x).col ∧ '\t' ∉ x.input.toList

def Plain (c : Char) : Prop :=
  c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\''

def Start (s : String) (a : Char) : Prop :=
  let x := run s 0
  levelsOf x = [] ∧ x.allowDirectives = true ∧ Content s 0 a ∧ Plain a ∧
    (run s 1).line = (prep x).line ∧ (prep x).col = 0 ∧ Colon s 1 0 ∧
    levelsOf (run s 2) = FrameLevel.map 0 :: levelsOf (run s 1)

def Enter (s : String) (i k : Nat) (c : Char) : Prop :=
  let x := run s i
  let p := prep x
  Content s i c ∧ Plain c ∧ (run s (i+1)).line = p.line ∧
    p.currentIndent < (p.col : Int) ∧ x.col ≠ 0 ∧
    FlowAdjacency.LastTokenReal x.tokens ∧ p.line ≠ x.line ∧ '\t' ∉ x.input.toList ∧
    Colon s (i+1) k ∧ levelsOf (run s (i+2)) = FrameLevel.map k :: levelsOf (run s (i+1))

def Keep (s : String) (i k : Nat) (c : Char) : Prop :=
  let x := run s i
  let p := prep x
  let y := run s (i+1)
  let q := prep y
  Content s i c ∧ Plain c ∧ y.line = p.line ∧
    (levelsOf p).head? = some (FrameLevel.map p.col) ∧
    (x.col = 0 ∨ p.col < x.col) ∧ '\t' ∉ x.input.toList ∧
    Colon s (i+1) k ∧ q.currentIndent < (q.col : Int) ∧
    (q.simpleKey.pos.col : Int) = q.currentIndent ∧ q.explicitKeyLine = none

/- The route records plain key heads and columns. Scanner facts below are checked independently of the grammar. -/
inductive Route where
  | stop
  | last (v : Char)
  | empty (c : Char) (k : Nat) (tail : Route)
  | more (v c : Char) (k : Nat) (tail : Route)
  | nested (c : Char) (k : Nat) (tail : Route)

def Fits (s : String) (i k : Nat) : Route → Prop
  | .stop => scanNextToken (run s i) = .ok none
  | .last v => Value s i k v ∧ scanNextToken (run s (i+1)) = .ok none
  | .empty c n r => (run s i).col ≠ 0 ∧ Keep s i n c ∧ Fits s (i+2) n r
  | .more v c n r => Value s i k v ∧ Keep s (i+1) n c ∧ Fits s (i+3) n r
  | .nested c n r => Enter s i n c ∧ Fits s (i+2) n r

def Accepted (s : String) (i : Nat) (ts : Array (Positioned YamlToken)) : Prop :=
  ∃ fuel, scanLoop (run s i) fuel = .ok ts

lemma advance {s i ts} (a : Accepted s i ts)
    (ok : scanNextToken (run s i) = .ok (some (run s (i+1)))) : Accepted s (i+1) ts := by
  obtain ⟨_ | fuel, h⟩ := a
  · simp [scanLoop] at h
  · exact ⟨fuel, by simpa only [scanLoop, ok] using h⟩

lemma done {s i ts} (a : Accepted s i ts) (f : TFrames0 (origin s) (run s i))
    (e : scanNextToken (run s i) = .ok none) : TraceOf s (tokenEvents ts) := by
  obtain ⟨_ | fuel, h⟩ := a
  · simp [scanLoop] at h
  simp only [scanLoop, e] at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i hd
  split at h
  · contradiction
  split at h
  · contradiction
  simp only [Except.ok.injEq] at h
  rw [← h]
  exact finish_of_tdepth0 f.depth0 (by simpa using hd) e

def Ready (s : String) (i k : Nat) (ts : Array (Positioned YamlToken)) : Prop :=
  ValueFrames (origin s) (run s i) k ∧ ScanBundle (run s i) ∧ Accepted s i ts

lemma later {s i n c ts} (f : TFrames0 (origin s) (run s i))
    (b : ScanBundle (run s i)) (a : Accepted s i ts)
    (save : (run s i).col = 0 → (prep (run s i)).simpleKey.possible = true ∧
      (prep (run s i)).simpleKey.pos.col = (prep (run s i)).col)
    (h : Keep s i n c) :
    ValueTail.openAt (run s (i+2)) n = false ∧ Ready s (i+2) n ts := by
  obtain ⟨⟨hf, pre, step, ok⟩, plain, line, top, down, tab,
    ⟨hk, _, pc, ic, ok', kl, behind, pos, _⟩, right, atTop, nek⟩ := h
  obtain ⟨ks, ht⟩ := List.head?_eq_some_iff.mp top
  have key : TKeyStay0 (origin s) (run s (i+1)) := by
    rcases keyStay_precise f hf save pre step plain line ht with key | bad | bad
    · exact key
    · omega
    · exact (tab bad.1).elim
  have keep := guarded_keyColon_of_keyStay0 hf pre step key hk (b.step ok) pc ic kl
    behind right atTop (fun _ hh => by rw [nek] at hh; cases hh)
  rw [pos] at keep
  exact ⟨keep.1, keep.2, (b.step ok).step ok', advance (advance a ok) ok'⟩

/-- Every later colon on the route closes its saved-key guard, including after pops. -/
def Guarded (s : String) (i : Nat) : Route → Prop
  | .stop | .last _ => True
  | .empty _ n r => ValueTail.openAt (run s (i+2)) n = false ∧ Guarded s (i+2) r
  | .more _ _ n r => ValueTail.openAt (run s (i+3)) n = false ∧ Guarded s (i+3) r
  | .nested _ _ r => Guarded s (i+2) r

lemma walk {s i k ts r} (h : Fits s i k r) (ready : Ready s i k ts) :
    Guarded s i r ∧ TraceOf s (tokenEvents ts) := by
  induction r generalizing i k with
  | stop => exact ⟨trivial, done ready.2.2 ready.1.1 h⟩
  | last v =>
    obtain ⟨⟨⟨hf, pre, step, ok⟩, right, pos, tab⟩, eof⟩ := h
    exact ⟨trivial, done (advance ready.2.2 ok) (ready.1.content hf pre step right pos tab) eof⟩
  | empty c n r ih =>
    obtain ⟨nz, keep, tail⟩ := h
    obtain ⟨guard, next⟩ := later ready.1.1 ready.2.1 ready.2.2 (fun hz => (nz hz).elim) keep
    obtain ⟨guards, trace⟩ := ih tail next
    exact ⟨⟨guard, guards⟩, trace⟩
  | more v c n r ih =>
    obtain ⟨⟨⟨hf, pre, step, ok⟩, right, pos, tab⟩, keep, tail⟩ := h
    have f := ready.1.content hf pre step right pos tab
    have save := keyAtStart_of_content f hf keep.1.1 pre step keep.1.2.1
    obtain ⟨guard, next⟩ := later f (ready.2.1.step ok) (advance ready.2.2 ok) save keep
    obtain ⟨guards, trace⟩ := ih tail next
    exact ⟨⟨guard, guards⟩, trace⟩
  | nested c n r ih =>
    obtain ⟨⟨⟨hf, pre, step, ok⟩, plain, line, right, col, real, afterLine, tab,
      ⟨fl, nz, pc, ic, ok', kl, behind, pos, rc⟩, lv⟩, tail⟩ := h
    obtain ⟨f, b, a⟩ := ready
    have key := f.nested hf pre step plain line right col real afterLine tab
    exact ih tail ⟨push key (b.step ok) fl nz pc ic kl behind pos rc lv,
      (b.step ok).step ok', advance (advance a ok) ok'⟩

/-- Trace leg for plain mapping keys along a checked route. A nested key pushes a
    level. A later key can keep a nonzero level or pop back to an ancestor. -/
lemma scan_trace {s a r ts} (first : Start s a) (rest : Fits s 2 0 r)
    (okScan : scan s = .ok ts) : Guarded s 2 r ∧ TraceOf s (tokenEvents ts) := by
  obtain ⟨lv, hd, ⟨hf, hp, hc, ok⟩, plain, line, hz, ⟨fl, col, pre, ic, ok', kl, behind, hk, right⟩, lv'⟩ := first
  obtain ⟨frames, b⟩ := seed s lv
  have key := rootKey_zero frames hf hd hp hc plain line hz
  have a0 : Accepted s 0 ts := ⟨(s.utf8ByteSize + 1) * 4, okScan⟩
  exact walk rest ⟨push key (b.step ok) fl col pre ic kl behind hk right lv',
    (b.step ok).step ok', advance (advance a0 ok) ok'⟩

end

lemma checked {s a r} (h : Start s a ∧ Fits s 2 0 r ∧ (scan s).toOption.isSome = true) :
    Guarded s 2 r ∧ ∃ ts, scan s = .ok ts ∧ TraceOf s (tokenEvents ts) := by
  obtain ⟨first, rest, ok⟩ := h
  cases eq : scan s with
  | error _ => rw [eq] at ok; contradiction
  | ok ts =>
    obtain ⟨guards, trace⟩ := scan_trace first rest eq
    exact ⟨guards, ts, rfl, trace⟩

lemma empty_trace : Guarded "a:\nb: c" 2 (.empty 'b' 0 (.last 'c')) ∧
    ∃ ts, scan "a:\nb: c" = .ok ts ∧ TraceOf "a:\nb: c" (tokenEvents ts) := by
  apply checked (a := 'a')
  simp only [Fits, Start, Keep, Value, Plain, Colon, Content, IndicatorStep, ContentStep]
  native_decide

lemma block_trace : Guarded "a: |\n  x\nb: c" 2 (.more '|' 'b' 0 (.last 'c')) ∧
    ∃ ts, scan "a: |\n  x\nb: c" = .ok ts ∧ TraceOf "a: |\n  x\nb: c" (tokenEvents ts) := by
  apply checked (a := 'a')
  simp only [Fits, Start, Keep, Value, Plain, Colon, Content, IndicatorStep, ContentStep]
  native_decide

lemma alias_trace : Guarded "a: &x\nb: *x" 2 (.more '&' 'b' 0 (.last '*')) ∧
    ∃ ts, scan "a: &x\nb: *x" = .ok ts ∧ TraceOf "a: &x\nb: *x" (tokenEvents ts) := by
  apply checked (a := 'a')
  simp only [Fits, Start, Keep, Value, Plain, Colon, Content, IndicatorStep, ContentStep]
  native_decide

lemma pop_trace : Guarded "a:\n  b: c\nd: e" 2 (.nested 'b' 2 (.more 'c' 'd' 0 (.last 'e'))) ∧
    ∃ ts, scan "a:\n  b: c\nd: e" = .ok ts ∧ TraceOf "a:\n  b: c\nd: e" (tokenEvents ts) := by
  apply checked (a := 'a')
  simp only [Fits, Start, Enter, Keep, Value, Plain, Colon, Content, IndicatorStep, ContentStep,
    FlowAdjacency.LastTokenReal]
  native_decide

lemma deep_trace : Guarded "a:\n  b: c\n  d: e\nf: g # tail" 2 (.nested 'b' 2 (.more 'c' 'd' 2 (.more 'e' 'f' 0 (.last 'g')))) ∧
    ∃ ts, scan "a:\n  b: c\n  d: e\nf: g # tail" = .ok ts ∧ TraceOf "a:\n  b: c\n  d: e\nf: g # tail" (tokenEvents ts) := by
  apply checked (a := 'a')
  simp only [Fits, Start, Enter, Keep, Value, Plain, Colon, Content, IndicatorStep, ContentStep,
    FlowAdjacency.LastTokenReal]
  native_decide

lemma mixed_trace : Guarded "a: b\nc: d\ne:\nf: g\nh:" 2 (.more 'b' 'c' 0 (.more 'd' 'e' 0 (.empty 'f' 0 (.more 'g' 'h' 0 .stop)))) ∧
    ∃ ts, scan "a: b\nc: d\ne:\nf: g\nh:" = .ok ts ∧ TraceOf "a: b\nc: d\ne:\nf: g\nh:" (tokenEvents ts) := by
  apply checked (a := 'a')
  simp only [Fits, Start, Keep, Value, Plain, Colon, Content, IndicatorStep, ContentStep]
  native_decide

lemma twoPops_trace : Guarded "a:\n  b:\n    c: d\n    e: f\n  g: h\ni: j" 2 (.nested 'b' 2 (.nested 'c' 4 (.more 'd' 'e' 4 (.more 'f' 'g' 2 (.more 'h' 'i' 0 (.last 'j')))))) ∧
    ∃ ts, scan "a:\n  b:\n    c: d\n    e: f\n  g: h\ni: j" = .ok ts ∧ TraceOf "a:\n  b:\n    c: d\n    e: f\n  g: h\ni: j" (tokenEvents ts) := by
  apply checked (a := 'a')
  simp only [Fits, Start, Enter, Keep, Value, Plain, Colon, Content, IndicatorStep, ContentStep,
    FlowAdjacency.LastTokenReal]
  native_decide

lemma lastEmpty_trace : Guarded "a:" 2 (.stop) ∧
    ∃ ts, scan "a:" = .ok ts ∧ TraceOf "a:" (tokenEvents ts) := by
  apply checked (a := 'a')
  simp only [Fits, Start, Plain, Colon, Content, IndicatorStep, ContentStep]
  native_decide

lemma comment_trace : Guarded "a: b # comment" 2 (.last 'b') ∧
    ∃ ts, scan "a: b # comment" = .ok ts ∧ TraceOf "a: b # comment" (tokenEvents ts) := by
  apply checked (a := 'a')
  simp only [Fits, Start, Value, Plain, Colon, Content, IndicatorStep, ContentStep]
  native_decide

/- The following position-specific checks additionally pin the frame stack and
    the guard at the named intermediate state. -/
lemma finish {s : String} {t : ScannerState} (h : TFrames0 (origin s) t)
    (hd : t.directivesPresent = false) (he : t.offset ≥ t.input.utf8ByteSize) :
    TraceOf s (tokenEvents t.tokens) := by
  obtain ⟨b, block, scanPos, ec, eo, p, stream, park, corr, flag⟩ := h.depth0
  cases b with
  | true => rw [flag rfl] at hd; cases hd
  | false =>
    have hp : p = [] := by cases park <;> rfl
    subst p
    have heq : scanPos.chars = [] := CharsFromOffset_unique corr.chars_from (.at_end _ he)
    obtain ⟨chars, col⟩ := scanPos
    change chars = [] at heq
    subst chars
    exact ⟨col, TPendingNode.total stream park (.withComment _ _ _ (.noSep _ _ (.eof _)) (.nil _))⟩

def Target (s : String) (i : Nat) : Prop :=
  TFrames0 (origin s) (run s i) ∧ ValueTail.openAt (run s i) 0 = false ∧
  levelsOf (run s i) = [FrameLevel.map 0] ∧
  ∃ tokens, scan s = .ok tokens ∧ TraceOf s (tokenEvents tokens)

def output (s : String) : Array (Positioned YamlToken) := (scan s).toOption.getD #[]

def First (s : String) : Prop :=
  let x := run s 0
  levelsOf x = [] ∧ x.allowDirectives = true ∧ Content s 0 'a' ∧
    (run s 1).line = (prep x).line ∧ (prep x).col = 0 ∧ Colon s 1 0 ∧
    levelsOf (run s 2) = FrameLevel.map 0 :: levelsOf (run s 1)

def Pop (s : String) : Prop :=
  let x := run s 2
  Content s 2 'b' ∧ (run s 3).line = (prep x).line ∧
    (prep x).currentIndent < ((prep x).col : Int) ∧ x.col ≠ 0 ∧
    FlowAdjacency.LastTokenReal x.tokens ∧ (prep x).line ≠ x.line ∧ '\t' ∉ x.input.toList ∧
    Colon s 3 2 ∧ levelsOf (run s 4) = FrameLevel.map 2 :: levelsOf (run s 3) ∧
    levelsOf (run s 5) = [FrameLevel.map 2, FrameLevel.map 0]

def Last (s : String) (i : Nat) (c d : Char) : Prop :=
  let x := run s i
  let p := prep x
  let y := run s (i+1)
  let q := prep y
  let t := run s (i+3)
  Content s i c ∧
    (c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'') ∧
    y.line = p.line ∧ levelsOf p = [FrameLevel.map p.col] ∧ p.col = 0 ∧
    Colon s (i+1) 0 ∧ q.currentIndent < (q.col : Int) ∧
    (q.simpleKey.pos.col : Int) = q.currentIndent ∧ q.explicitKeyLine = none ∧
    levelsOf (run s (i+2)) = [FrameLevel.map 0] ∧ Value s (i+2) 0 d ∧
    t.directivesPresent = false ∧ t.offset ≥ t.input.utf8ByteSize ∧
    scan s = .ok (output s) ∧ tokenEvents (output s) = tokenEvents t.tokens

lemma first {s : String} (h : First s) :
    ValueFrames (origin s) (run s 2) 0 ∧ ScanBundle (run s 2) := by
  obtain ⟨lv, hd, ⟨hf, hp, hc, ok⟩, line, hz, ⟨fl, col, pre, ic, ok', kl, behind, hk, right⟩, lv'⟩ := h
  obtain ⟨frames, b⟩ := seed s lv
  have key := rootKey_zero frames hf hd hp hc (by decide) line hz
  exact ⟨push key (b.step ok) fl col pre ic kl behind hk right lv', (b.step ok).step ok'⟩

lemma last {s : String} {i : Nat} {c d : Char}
    (frames : TFrames0 (origin s) (run s i)) (b : ScanBundle (run s i))
    (save : (run s i).col = 0 → (prep (run s i)).simpleKey.possible = true ∧
      (prep (run s i)).simpleKey.pos.col = (prep (run s i)).col)
    (h : Last s i c d) : Target s (i+2) := by
  obtain ⟨⟨hf, pre, step, ok⟩, plain, line, top, hz,
    ⟨hk, _, pc, ic, _, kl, behind, pos, _⟩, right, atTop, nek, lv,
    ⟨⟨fl, pv, dv, _⟩, r, v, tab⟩, hd, he, hs, ev⟩ := h
  have keep := keepEntry (ks := []) frames b hf save pre step ok plain line top hz hk pc ic kl
    behind right atTop (fun _ h => by rw [nek] at h; cases h)
  rw [pos] at keep
  refine ⟨keep.2.1, keep.1, lv, output s, hs, ?_⟩
  rw [ev]
  exact finish (keep.2.content fl pv dv r v tab) hd he

lemma afterValue {s : String} {i k : Nat} {a c d : Char}
    (frames : ValueFrames (origin s) (run s i) k) (b : ScanBundle (run s i))
    (h : Value s i k a ∧ Last s (i+1) c d) : Target s (i+3) := by
  obtain ⟨⟨⟨hf, pre, step, ok⟩, right, pos, tab⟩, rest⟩ := h
  have f := frames.content hf pre step right pos tab
  exact last f (b.step ok) (keyAtStart_of_content f hf rest.1.1 pre step rest.1.2.1) rest

lemma two {s : String} {a c d : Char}
    (h : First s ∧ Value s 2 0 a ∧ Last s 3 c d) : Target s 5 :=
  afterValue (first h.1).1 (first h.1).2 h.2

lemma nested {s : String} (h : First s ∧ Pop s ∧ Value s 4 2 'c' ∧ Last s 5 'd' 'e') :
    Target s 7 ∧ levelsOf (run s 5) = [FrameLevel.map 2, FrameLevel.map 0] := by
  obtain ⟨root, ⟨⟨hf, pre, step, ok⟩, line, r, col, real, later, tab,
    ⟨fl, nz, pc, ic, ok', kl, behind, pos, right⟩, lv, twoLevels⟩, rest⟩ := h
  obtain ⟨f, b⟩ := first root
  have key := f.nested hf pre step (by decide) line r col real later tab
  have inner := push key (b.step ok) fl nz pc ic kl behind pos right lv
  exact ⟨afterValue inner ((b.step ok).step ok') rest, twoLevels⟩

lemma empty_keep : Target "a:\nb: c" 4 := by
  have h : First "a:\nb: c" ∧ (run "a:\nb: c" 2).col ≠ 0 ∧ Last "a:\nb: c" 2 'b' 'c' := by
    unfold First Last Value Colon Content IndicatorStep ContentStep
    dsimp only
    native_decide
  exact last (first h.1).1.1 (first h.1).2 (fun hz => (h.2.1 hz).elim) h.2.2

lemma anchor_keep : Target "a: &x\nb: *x" 5 :=
  two (a := '&') (c := 'b') (d := '*') (by
    unfold First Last Value Colon Content IndicatorStep ContentStep
    dsimp only
    native_decide)

lemma block_keep : Target "a: |\n  x\nb: c" 5 :=
  two (a := '|') (c := 'b') (d := 'c') (by
    unfold First Last Value Colon Content IndicatorStep ContentStep
    dsimp only
    native_decide)

lemma plain_keep : Target "a: b\nc: d" 5 :=
  two (a := 'b') (c := 'c') (d := 'd') (by
    unfold First Last Value Colon Content IndicatorStep ContentStep
    dsimp only
    native_decide)

private lemma content_unique {s i c p t} (fact : Content s i c)
    (pre : scanNextToken_preprocess (run s i) = .ok (some (p, c))) (step : ContentStep p t c) :
    t = run s (i+1) := by
  rw [fact.2.1] at pre
  cases pre
  have h := step.2.2
  rw [fact.2.2.1.2.2] at h
  cases h
  rfl

private lemma colon_unique {s i k p t} (fact : Colon s i k)
    (pre : scanNextToken_preprocess (run s i) = .ok (some (p, ':'))) (step : IndicatorStep p t ':') :
    t = run s (i+1) := by
  rw [fact.2.2.1] at pre
  cases pre
  have h := step.2
  rw [fact.2.2.2.1.2] at h
  cases h
  rfl

private lemma pop_steps : First "a:\n  b: c\nd: e" ∧ Pop "a:\n  b: c\nd: e" ∧ Value "a:\n  b: c\nd: e" 4 2 'c' ∧ Last "a:\n  b: c\nd: e" 5 'd' 'e' := by
  unfold First Pop Last Value Colon Content IndicatorStep ContentStep FlowAdjacency.LastTokenReal
  dsimp only
  native_decide

lemma pop_keep : Target "a:\n  b: c\nd: e" 7 ∧
    levelsOf (run "a:\n  b: c\nd: e" 5) = [FrameLevel.map 2, FrameLevel.map 0] :=
  nested pop_steps

/-- The fourteen premises of P225.popStr_keep determine the actual scanner states.
    This gives its frame conclusion directly, together with the guard and full trace. -/
public lemma popStr_closed {p1 t1 p2 t2 p3 t3 p4 t4 p5 t5 p6 t6 p7 t7 : ScannerState}
    (h_pre1 : scanNextToken_preprocess (scanSeed "a:\n  b: c\nd: e") = .ok (some (p1, 'a')))
    (h_c1 : ContentStep p1 t1 'a')
    (h_pre2 : scanNextToken_preprocess t1 = .ok (some (p2, ':')))
    (h_c2 : IndicatorStep p2 t2 ':')
    (h_pre3 : scanNextToken_preprocess t2 = .ok (some (p3, 'b')))
    (h_c3 : ContentStep p3 t3 'b')
    (h_pre4 : scanNextToken_preprocess t3 = .ok (some (p4, ':')))
    (h_c4 : IndicatorStep p4 t4 ':')
    (h_pre5 : scanNextToken_preprocess t4 = .ok (some (p5, 'c')))
    (h_c5 : ContentStep p5 t5 'c')
    (h_pre6 : scanNextToken_preprocess t5 = .ok (some (p6, 'd')))
    (h_c6 : ContentStep p6 t6 'd')
    (h_pre7 : scanNextToken_preprocess t6 = .ok (some (p7, ':')))
    (h_c7 : IndicatorStep p7 t7 ':') :
    TFrames0 ⟨"a:\n  b: c\nd: e".toList, 0⟩ t7 ∧ ValueTail.openAt t7 0 = false ∧
    levelsOf t7 = [FrameLevel.map 0] ∧
    ∃ ts, scan "a:\n  b: c\nd: e" = .ok ts ∧ TraceOf "a:\n  b: c\nd: e" (tokenEvents ts) := by
  obtain ⟨firstStep, inner, valStep, lastStep⟩ := pop_steps
  have e1 := content_unique firstStep.2.2.1 h_pre1 h_c1
  subst t1
  have e2 := colon_unique firstStep.2.2.2.2.2.1 h_pre2 h_c2
  subst t2
  have e3 := content_unique inner.1 h_pre3 h_c3
  subst t3
  have e4 := colon_unique inner.2.2.2.2.2.2.2.1 h_pre4 h_c4
  subst t4
  have e5 := content_unique valStep.1 h_pre5 h_c5
  subst t5
  have e6 := content_unique lastStep.1 h_pre6 h_c6
  subst t6
  have e7 := colon_unique lastStep.2.2.2.2.2.1 h_pre7 h_c7
  subst t7
  exact ⟨pop_keep.1.1, pop_keep.1.2.1, pop_keep.1.2.2.1, pop_trace.2⟩

end LaterEntry
