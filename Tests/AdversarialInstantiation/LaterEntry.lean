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

def First (s : String) : Prop :=
  let x := run s 0
  levelsOf x = [] ∧ x.allowDirectives = true ∧ Content s 0 'a' ∧
    (run s 1).line = (prep x).line ∧ (prep x).col = 0 ∧ Colon s 1 0 ∧
    levelsOf (run s 2) = FrameLevel.map 0 :: levelsOf (run s 1)

def Value (s : String) (i k : Nat) (c : Char) : Prop :=
  let x := run s i
  Content s i c ∧ (prep x).currentIndent < ((prep x).col : Int) ∧
    k < (prep x).col ∧ '\t' ∉ x.input.toList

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

lemma pop_keep : Target "a:\n  b: c\nd: e" 7 ∧
    levelsOf (run "a:\n  b: c\nd: e" 5) = [FrameLevel.map 2, FrameLevel.map 0] :=
  nested (by
    unfold First Pop Last Value Colon Content IndicatorStep ContentStep FlowAdjacency.LastTokenReal
    dsimp only
    native_decide)

end LaterEntry
