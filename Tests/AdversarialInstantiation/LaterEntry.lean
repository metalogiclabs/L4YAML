module

public import Tests.AdversarialInstantiation.Visited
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

set_option maxHeartbeats 4000000

lemma key_depth {s i k ks} (key : TKeyFramesOn ks (origin s) (run s (i+1)))
    (ok : scanNextToken (run s i) = .ok (some (run s (i+1))))
    (col : Colon s (i+1) k) : TDepth0 (origin s) (run s (i+1)) := by
  obtain ⟨fl, nz, pre, _, _, _, _, pos, right⟩ := col
  obtain ⟨bl, sn, _, _, gram, _, _, _, _, stream, corr, _, _, trail, gate, _, _, _, nd, _, _⟩ := key
  have nf : (prep (run s (i+1))).inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ pre, fl]; rfl
  obtain ⟨m, w, p, split, ws, _, cp, pk, _⟩ :=
    preprocess_some_ssl_comments_landing _ _ _ _ corr pre trail gate
  have residue : InlineResidue sn ':' := by
    rcases split with ⟨_, _, save⟩ | hs
    · have eq := (save (by rwa [corr.col_eq]) nf).2.1
      omega
    · exact inline_residue_of_landing ⟨hs.1, hs.2.1⟩ ws pk cp (preprocess_some_peek pre)
  have off := Nat.lt_of_le_of_lt (Nat.zero_le _) (ScannerCorrectness.scanNextToken_progress _ _ ok)
  refine ⟨false, bl, sn, _, _, [], stream,
    .pendingContent _ _ sn _ _ ?_ (.nil _) ?_ off nd, corr, nofun⟩
  · intro mid h
    exact (sslComments_refutes_inline_residue h (.inr (.inl rfl)) residue).elim
  · rintro _ _ ⟨_, hash⟩
    have h := LineOpenGuard.head_of_peek corr hash
    obtain ⟨_, _, whites, head⟩ := residue
    cases whites with
    | nil => rw [head] at h; contradiction
    | cons _ _ _ hw _ => cases hw <;> cases h

inductive Through (s : String) : ScannerState → Prop where
  | last {sc} : sc.flowLevel = 0 → TDepth0 (origin s) sc →
      scanNextToken sc = .ok none → Through s sc
  | step {sc t} : sc.flowLevel = 0 → TDepth0 (origin s) sc →
      scanNextToken sc = .ok (some t) → Through s t → Through s sc

lemma Through.depth {s sc} (p : Through s sc) : sc.flowLevel = 0 ∧ TDepth0 (origin s) sc := by
  cases p <;> exact ⟨by assumption, by assumption⟩

lemma Through.tail {s sc t} (p : Through s sc) (step : scanNextToken sc = .ok (some t)) :
    Through s t := by
  cases p with
  | last _ _ e => rw [e] at step; cases step
  | step _ _ eq q => rw [eq] at step; cases step; exact q

lemma Through.gap {s} (p : Through s (scanSeed s)) :
    ScanTraceGap (Visited s) (Visited s) s := by
  apply canonical_gap.mp
  apply gap_iff_block_exits.mpr
  intro sc t v zero step
  have q : Through s sc := by
    clear zero step
    induction v with
    | seed => exact p
    | step _ e ih => exact ih.tail e
  have h := (q.tail step).depth
  exact ⟨fun _ => h.2, fun pos => by omega⟩

lemma eof_zero {s i ts} (a : Accepted s i ts) (e : scanNextToken (run s i) = .ok none) :
    (run s i).flowLevel = 0 := by
  obtain ⟨_ | fuel, h⟩ := a
  · simp [scanLoop] at h
  simp only [scanLoop, e] at h
  split at h
  · contradiction
  · omega

lemma keep_through {s i n c ts} (f : TFrames0 (origin s) (run s i))
    (b : ScanBundle (run s i)) (a : Accepted s i ts)
    (save : (run s i).col = 0 → (prep (run s i)).simpleKey.possible = true ∧
      (prep (run s i)).simpleKey.pos.col = (prep (run s i)).col)
    (h : Keep s i n c)
    (ih : Ready s (i+2) n ts → Through s (run s (i+2))) :
    Through s (run s i) := by
  have tail := ih (later f b a save h).2
  obtain ⟨⟨hf, pre, step, ok⟩, plain, line, top, down, tab, colon, _⟩ := h
  obtain ⟨ks, ht⟩ := List.head?_eq_some_iff.mp top
  rcases keyStay_precise f hf save pre step plain line ht with ⟨_, key, _⟩ | bad | bad
  · exact .step hf f.depth0 ok (.step colon.1 (key_depth key ok colon) colon.2.2.2.2.1 tail)
  · omega
  · exact (tab bad.1).elim

lemma through {s i k ts r} (h : Fits s i k r) (ready : Ready s i k ts) :
    Through s (run s i) := by
  induction r generalizing i k with
  | stop => exact .last (eof_zero ready.2.2 h) ready.1.1.depth0 h
  | last v =>
    obtain ⟨⟨⟨hf, pre, step, ok⟩, right, pos, tab⟩, eof⟩ := h
    exact .step hf ready.1.1.depth0 ok (.last (eof_zero (advance ready.2.2 ok) eof)
      (ready.1.content hf pre step right pos tab).depth0 eof)
  | empty c n r ih =>
    obtain ⟨nz, keep, tail⟩ := h
    exact keep_through ready.1.1 ready.2.1 ready.2.2 (fun hz => (nz hz).elim) keep (ih tail)
  | more v c n r ih =>
    obtain ⟨⟨⟨hf, pre, step, ok⟩, right, pos, tab⟩, keep, tail⟩ := h
    have f := ready.1.content hf pre step right pos tab
    have save := keyAtStart_of_content f hf keep.1.1 pre step keep.1.2.1
    exact .step hf ready.1.1.depth0 ok
      (keep_through f (ready.2.1.step ok) (advance ready.2.2 ok) save keep (ih tail))
  | nested c n r ih =>
    obtain ⟨⟨⟨hf, pre, step, ok⟩, plain, line, right, col, real, afterLine, tab, colon, lv⟩, tail⟩ := h
    obtain ⟨f, b, a⟩ := ready
    have key := f.nested hf pre step plain line right col real afterLine tab
    have kd := key_depth key ok colon
    obtain ⟨fl, nz, pc, ic, ok', kl, behind, pos, rc⟩ := colon
    exact .step hf f.1.depth0 ok (.step fl kd ok' (ih tail
      ⟨push key (b.step ok) fl nz pc ic kl behind pos rc lv,
        (b.step ok).step ok', advance (advance a ok) ok'⟩))

lemma mapping_gap {s a r ts} (first : Start s a) (rest : Fits s 2 0 r)
    (okScan : scan s = .ok ts) : ScanTraceGap (Visited s) (Visited s) s := by
  obtain ⟨lv, hd, ⟨hf, hp, hc, ok⟩, plain, line, hz, colon, lv'⟩ := first
  obtain ⟨frames, b⟩ := seed s lv
  have key := rootKey_zero frames hf hd hp hc plain line hz
  have kd := key_depth key ok colon
  obtain ⟨fl, col, pre, ic, ok', kl, behind, hk, right⟩ := colon
  have a0 : Accepted s 0 ts := ⟨(s.utf8ByteSize + 1) * 4, okScan⟩
  exact Through.gap (.step hf frames.depth0 ok (.step fl kd ok' (through rest
    ⟨push key (b.step ok) fl col pre ic kl behind hk right lv',
      (b.step ok).step ok', advance (advance a0 ok) ok'⟩)))

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000

def headAt (s : String) (i : Nat) : Char :=
  match scanNextToken_preprocess (run s i) with
  | .ok (some (_, c)) => c
  | _ => default

def savedAt (s : String) (i : Nat) : Nat := (prep (run s (i+1))).simpleKey.pos.col

def Reads (s : String) (i k : Nat) : Nat → Prop
  | 0 => False
  | n+1 =>
    scanNextToken (run s i) = .ok none ∨
    (Value s i k (headAt s i) ∧ scanNextToken (run s (i+1)) = .ok none) ∨
    ((run s i).col ≠ 0 ∧ Keep s i (savedAt s i) (headAt s i) ∧
      Reads s (i+2) (savedAt s i) n) ∨
    (Value s i k (headAt s i) ∧ Keep s (i+1) (savedAt s (i+1)) (headAt s (i+1)) ∧
      Reads s (i+3) (savedAt s (i+1)) n) ∨
    (Enter s i (savedAt s i) (headAt s i) ∧ Reads s (i+2) (savedAt s i) n)

lemma read_sound {s i k n} (h : Reads s i k n) : ∃ r, Fits s i k r := by
  induction n generalizing i k with
  | zero => exact False.elim h
  | succ n ih =>
    rcases h with e | v | ⟨nz, keep, t⟩ | ⟨v, keep, t⟩ | ⟨enter, t⟩
    · exact ⟨.stop, e⟩
    · exact ⟨.last (headAt s i), v⟩
    · obtain ⟨r, hr⟩ := ih t
      exact ⟨.empty (headAt s i) (savedAt s i) r, nz, keep, hr⟩
    · obtain ⟨r, hr⟩ := ih t
      exact ⟨.more (headAt s i) (headAt s (i+1)) (savedAt s (i+1)) r, v, keep, hr⟩
    · obtain ⟨r, hr⟩ := ih t
      exact ⟨.nested (headAt s i) (savedAt s i) r, enter, hr⟩

lemma Content.head {s i c} (h : Content s i c) : headAt s i = c := by
  unfold headAt
  rw [h.2.1]

lemma Enter.saved {s i k c} (h : Enter s i k c) : savedAt s i = k :=
  h.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1

lemma Keep.saved {s i k c} (h : Keep s i k c) : savedAt s i = k :=
  h.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1

lemma lessFuel {s i ts n} (h : scanLoop (run s i) n = .ok ts)
    (step : scanNextToken (run s i) = .ok (some (run s (i+1)))) :
    ∃ m, m < n ∧ scanLoop (run s (i+1)) m = .ok ts := by
  cases n with
  | zero => simp [scanLoop] at h
  | succ m => exact ⟨m, by omega, by simpa only [scanLoop, step] using h⟩

lemma read_complete {s i k r n ts fuel} (h : Fits s i k r)
    (ok : scanLoop (run s i) fuel = .ok ts) (le : fuel ≤ n) : Reads s i k n := by
  induction r generalizing i k n fuel <;> cases n
  all_goals try
    have z : fuel = 0 := by omega
    subst fuel
    simp [scanLoop] at ok
  case stop.succ => exact .inl h
  case last.succ =>
    obtain ⟨v, e⟩ := h
    rw [Reads, v.1.head]
    exact .inr (.inl ⟨v, e⟩)
  case empty.succ c k' r ih n =>
    obtain ⟨nz, keep, t⟩ := h
    obtain ⟨_, lt, a⟩ := lessFuel ok keep.1.2.2.2
    obtain ⟨_, lt', b⟩ := lessFuel a keep.2.2.2.2.2.2.1.2.2.2.2.1
    rw [Reads, keep.1.head, keep.saved]
    exact .inr (.inr (.inl ⟨nz, keep, ih t b (by omega)⟩))
  case more.succ v c k' r ih n =>
    obtain ⟨val, keep, t⟩ := h
    obtain ⟨_, l, av⟩ := lessFuel ok val.1.2.2.2
    obtain ⟨_, lt, a⟩ := lessFuel av keep.1.2.2.2
    obtain ⟨_, lt', b⟩ := lessFuel a keep.2.2.2.2.2.2.1.2.2.2.2.1
    rw [Reads, val.1.head, keep.1.head, keep.saved]
    exact .inr (.inr (.inr (.inl ⟨val, keep, ih t b (by omega)⟩)))
  case nested.succ c k' r ih n =>
    obtain ⟨enter, t⟩ := h
    obtain ⟨_, lt, a⟩ := lessFuel ok enter.1.2.2.2
    obtain ⟨_, lt', b⟩ := lessFuel a enter.2.2.2.2.2.2.2.2.1.2.2.2.2.1
    rw [Reads, enter.1.head, enter.saved]
    exact .inr (.inr (.inr (.inr ⟨enter, ih t b (by omega)⟩)))


def Recognized (s : String) : Prop :=
  Start s (headAt s 0) ∧ Reads s 2 0 ((s.utf8ByteSize + 1) * 4)

lemma recognized_iff {s ts} (okScan : scan s = .ok ts) :
    Recognized s ↔ ∃ a r, Start s a ∧ Fits s 2 0 r := by
  constructor
  · rintro ⟨start, read⟩
    obtain ⟨r, rest⟩ := read_sound read
    exact ⟨_, r, start, rest⟩
  · rintro ⟨a, r, start, rest⟩
    have h : scanLoop (run s 0) ((s.utf8ByteSize + 1) * 4) = .ok ts := okScan
    obtain ⟨_, lt, h1⟩ := lessFuel h start.2.2.1.2.2.2
    obtain ⟨_, lt', h2⟩ := lessFuel h1 start.2.2.2.2.2.2.1.2.2.2.2.1
    exact ⟨by rw [start.2.2.1.head]; exact start, read_complete rest h2 (by omega)⟩

lemma recognized_gap {s ts} (okScan : scan s = .ok ts) (h : Recognized s) :
    ScanTraceGap (Visited s) (Visited s) s := by
  obtain ⟨a, r, first, rest⟩ := (recognized_iff okScan).mp h
  exact mapping_gap first rest okScan

end

local instance (s : String) (i k : Nat) (c : Char) : Decidable (Keep s i k c) := by
  unfold Keep Plain Colon Content IndicatorStep ContentStep
  dsimp only
  infer_instance
local instance (s : String) (i k : Nat) (c : Char) : Decidable (Enter s i k c) := by
  unfold Enter Plain Colon Content IndicatorStep ContentStep FlowAdjacency.LastTokenReal
  dsimp only
  infer_instance
local instance (s : String) (i k : Nat) (c : Char) : Decidable (Value s i k c) := by
  unfold Value Content ContentStep
  dsimp only
  infer_instance
local instance (s : String) (c : Char) : Decidable (Start s c) := by
  unfold Start Plain Colon Content IndicatorStep ContentStep
  dsimp only
  infer_instance

def readB (s : String) (i k : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    decide (scanNextToken (run s i) = .ok none) ||
    (decide (Value s i k (headAt s i)) && decide (scanNextToken (run s (i+1)) = .ok none)) ||
    (decide ((run s i).col ≠ 0) && decide (Keep s i (savedAt s i) (headAt s i)) &&
      readB s (i+2) (savedAt s i) n) ||
    (decide (Value s i k (headAt s i)) && decide (Keep s (i+1) (savedAt s (i+1)) (headAt s (i+1))) &&
      readB s (i+3) (savedAt s (i+1)) n) ||
    (decide (Enter s i (savedAt s i) (headAt s i)) && readB s (i+2) (savedAt s i) n)

lemma readB_iff (s : String) (i k n : Nat) : readB s i k n = true ↔ Reads s i k n := by
  induction n generalizing i k with
  | zero => simp [readB, Reads]
  | succ n ih => simp only [readB, Reads, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      ih, or_assoc, and_assoc]

local instance (s : String) : Decidable (Recognized s) := by
  unfold Recognized
  rw [← readB_iff]
  infer_instance

example : Recognized "a:\n  b:\n    c: d\n    e: f\n  g: h\ni: j" := by native_decide
example : Recognized "a: |\n  x\nb: c" := by native_decide
example : ¬ Recognized "" := by native_decide
example : ¬ Recognized "a: [b]" := by native_decide
end LaterEntry

namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public section
open L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf.DocBridge L4YAML.Proofs.CouplingBridge
variable {input : String}
/-- The first open already has the bare-document continuation. -/
lemma seed_flow {t : ScannerState} (step : scanNextToken (scanSeed input) = .ok (some t))
    (pos : 1 ≤ t.flowLevel) : FlowInv ⟨input.toList, 0⟩ t := by
  obtain ⟨z, _, _, b⟩ := scanSeed_depth0 input
  apply flow_open_step _ _ _ step z pos
  intro prep c hp
  obtain ⟨sp, str, _, _, flow, pend, corr, _⟩ := StreamAccum.seed_accum input (scanSeed input) rfl
  obtain ⟨sp', _, corr', col, hpref⟩ := StreamAccum.initial_stream_and_prefix input
  obtain rfl := CouplingBridge.ScannerSurfCorr_unique corr' corr
  refine ⟨_, _, _, _, _, _, [], [], 0, str, .nil _, tflowStackK_of_depth0 z flow, pend,
    corr, b, .single _ _ _ _ [] [] hpref (.none _) (.nil _), ?_,
    .inr (.inl ⟨rfl, col, by simpa using TLYamlStream.bareRoute hpref⟩)⟩
  rw [preprocess_goOut hp]
  have h_toks : ∀ sc : ScannerState, sc.tokens.toList = [] →
      goOut (sc.emit .streamStart).tokens.toList [] = ([], []) := by
    intro sc hsc
    simpa using (TSLYamlStream.seed input.toList (sc.emit .streamStart)
      (by intro t ht; simp [ScannerState.emit, hsc] at ht; simp [ht])).events
  unfold scanSeed
  split
  · rw [ScannerCorrectness.consumeBOM_preserves_tokens]
    exact h_toks _ (by simp [ScannerState.mk'])
  · exact h_toks _ (by simp [ScannerState.mk'])

/-- A root flow may contain any number of nested opens, content and close steps.
    The empty stream also satisfies this condition. -/
lemma root_flow_gap (h : ∀ sc t, Visited input sc → sc.flowLevel = 0 →
    scanNextToken sc = .ok (some t) → sc = scanSeed input ∧ 1 ≤ t.flowLevel) :
    ScanTraceGap (Visited input) (Visited input) input := by
  apply canonical_gap.mp
  apply gap_iff_block_exits.mpr
  intro sc t v z step
  obtain ⟨rfl, pos⟩ := h sc t v z step
  exact ⟨fun hz => by omega, seed_flow step⟩

end
end L4YAML.Proofs.Serialization.TraceOf.StreamBridge

namespace LaterEntry
public section

/-- The collection may nest arbitrarily. Once it closes, only EOF remains. -/
def terminal (x : ScannerState) : Nat → Bool
  | 0 => false
  | n+1 => match scanNextToken x with
    | .ok none => true
    | .ok (some t) => 0 < x.flowLevel && terminal t n
    | .error _ => false

def TailFlow (x : ScannerState) := ∃ n, terminal x n = true

lemma TailFlow.step {x y} (h : TailFlow x) (e : scanNextToken x = .ok (some y)) :
    0 < x.flowLevel ∧ TailFlow y := by
  obtain ⟨n,h⟩ := h
  cases n with
  | zero => cases h
  | succ n =>
    simp [terminal, e] at h
    exact ⟨h.1, n, h.2⟩

lemma value_open {s x y p c k} (v : ValueFrames (origin s) x k)
    (d : Depth0 (origin s) x) (z : x.flowLevel = 0) (nd : x.directivesPresent = false)
    (pre : scanNextToken_preprocess x = .ok (some (p,c)))
    (right : k < p.col) (tab : '\t' ∉ x.input.toList)
    (step : scanNextToken x = .ok (some y)) (pos : 1 ≤ y.flowLevel) : FlowInv (origin s) y := by
  apply flow_open_step _ _ _ step z pos
  intro q a h
  rw [pre] at h
  cases h
  obtain ⟨_, bl, sn, ec, ev, str, corr, route, floor, next⟩ := v
  obtain ⟨b, g, w, f, sn', sg, fl, pend, hd, cr, stack⟩ := d.2.1
  obtain rfl := ScannerSurfCorr_unique cr corr
  cases b with
  | true => rw [hd rfl] at nd; cases nd
  | false =>
    refine ⟨g, w, w, f, _, bl, ec, ev, k+1, sg, stack, tflowStackK_of_depth0 z fl, pend,
      corr, d.2.2, str.stream, (preprocess_goOut pre).trans str.events,
      .inl ⟨.mapValue k ev (fun m es h => (route m es h).close), floor, next, ?_⟩⟩
    rintro pp mid cp ssl hz ⟨j, sx, hj, hi, _, stop⟩
    rcases stop with rfl | ht
    · have hcol := SIndent_col hi
      rw [cp.col_eq] at hcol
      omega
    · have hs := (SurfaceSpan.sIndent_suffix hi).trans (SurfaceSpan.sslComments_suffix ssl)
      obtain ⟨_, hp, _⟩ := corr.input_prefix
      apply tab
      rw [hp]
      exact List.mem_append_right _ (hs.subset (List.mem_of_mem_head? ht))

def FlowValue (s : String) (c : Char) (n : Nat) : Prop :=
  let x := run s 2
  x.flowLevel = 0 ∧ x.directivesPresent = false ∧
  scanNextToken_preprocess x = .ok (some (prep x,c)) ∧ 0 < (prep x).col ∧
  '\t' ∉ x.input.toList ∧ scanNextToken x = .ok (some (run s 3)) ∧
  1 ≤ (run s 3).flowLevel ∧ terminal (run s 3) n = true

lemma flowValue_gap {s a c n} (first : Start s a) (last : FlowValue s c n) :
    ScanTraceGap (Visited s) (Visited s) s := by
  obtain ⟨lv, hd, ⟨hf, hp, hc, ok⟩, plain, line, hz, colon, lv'⟩ := first
  obtain ⟨frames, b⟩ := seed s lv
  have key := rootKey_zero frames hf hd hp hc plain line hz
  have kd := key_depth key ok colon
  obtain ⟨fl, col, pre, ic, ok', kl, behind, hk, right⟩ := colon
  have v := push key (b.step ok) fl col pre ic kl behind hk right lv'
  obtain ⟨z, nd, hp2, r, tab, ok2, pos, tail⟩ := last
  apply canonical_gap.mp
  refine ⟨fun x => x = run s 0 ∨ x = run s 1 ∨ x = run s 2 ∨ TailFlow x, TailFlow,
    .inl rfl, ?_, ?_, fun _ _ e _ _ h => (h.step e).2,
    fun _ _ e _ _ _ h => .inr (.inr (.inr (h.step e).2))⟩
  · rintro x t e zero zt ⟨_, rfl | rfl | rfl | h⟩
    · rw [ok] at e; cases e
      exact ⟨fun _ _ _ => kd, .inr (.inl rfl)⟩
    · rw [ok'] at e; cases e
      exact ⟨fun _ _ _ => v.1.depth0, .inr (.inr (.inl rfl))⟩
    · rw [ok2] at e; cases e; omega
    · have := (h.step e).1; omega
  · rintro x t e zero ht ⟨d, rfl | rfl | rfl | h⟩
    · rw [ok] at e; cases e; change 1 ≤ (run s 1).flowLevel at ht; omega
    · rw [ok'] at e; cases e; change 1 ≤ (run s 2).flowLevel at ht; omega
    · rw [ok2] at e; cases e
      exact ⟨fun _ => value_open v d z nd hp2 r tab ok2 pos, n, tail⟩
    · have := (h.step e).1; omega
end

example : ScanTraceGap (Visited "a: [b]") (Visited "a: [b]") "a: [b]" := by
  apply flowValue_gap (a := 'a') (c := '[') (n := 4)
  · unfold Start Plain Colon Content IndicatorStep ContentStep; dsimp only; native_decide
  · unfold FlowValue; dsimp only; native_decide

end LaterEntry
namespace LaterEntry
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000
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
