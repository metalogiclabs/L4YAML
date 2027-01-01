import qualification.WhiteBridge
import qualification.Invariant
import qualification.BlockBridge

open L4YAML L4YAML.Scanner L4YAML.Indexed
open L4YAML.Scanner.Indexed L4YAML.Scanner.Indexed.ScannerStateIx
open ScannerFuture ScannerFuture.BehaviouralCongruence

namespace CursorBridge.Future

variable {i : String}

/-- A test script may replace either timestamp independently, even between
    pushing a key and restoring it. A refused dispatch and an error stay distinct. -/
inductive Op where
  | key (k : KeyMove)
  | stamp (a b : Nat)
  | flow (c : Char)

inductive Machine (i : String) where
  | old (s : ScannerState)
  | new (y : ScannerStateIx i)
  | failed (e : ScanError)
  | refused

open Machine

def step : Machine i → Op → Machine i
  | old s, .key k => old (leftMove s k)
  | new y, .key k => new (rightMove y k)
  | old s, .stamp a _ => old (retimeL s a)
  | new y, .stamp _ b => new (retimeR y b)
  | old s, .flow c =>
    match scanNextToken_dispatchFlowIndicators s c with
    | .error e => failed e
    | .ok none => refused
    | .ok (some t) => old t
  | new y, .flow c =>
    match scanNextTokenIx_dispatchFlowIndicators y c with
    | .error e => failed e
    | .ok none => refused
    | .ok (some z) => new z
  | failed e, _ => failed e
  | refused, _ => refused

def scripts (i : String) : ActionMonoid (List Op) (Machine i) where
  one := []
  mul a b := b ++ a
  act a s := a.foldl step s
  one_mul := List.append_nil
  mul_one := List.nil_append
  mul_assoc a b c := (List.append_assoc c b a).symm
  one_act _ := rfl
  mul_act _ _ _ := List.foldl_append

def links : Machine i → Machine i → Prop
  | old s, new y => Nested s y
  | failed e, failed f => e = f
  | refused, refused => True
  | _, _ => False

theorem stable (m n : Machine i) (h : links m n) (a : Op) :
    links (step m a) (step n a) := by
  cases m <;> cases n <;> simp only [links] at h <;> try contradiction
  case old.new s y =>
    cases a with
    | key k => exact h.step k
    | stamp u v => exact h.retime u v
    | flow c =>
      have e := h.flowDispatch c
      simp only [step]
      cases l : scanNextToken_dispatchFlowIndicators s c <;>
        cases r : scanNextTokenIx_dispatchFlowIndicators y c <;>
        simp only [l,r,Outcome] at e <;> try contradiction
      case error.error => exact e
      case ok.ok x z =>
        cases x <;> cases z <;> exact e
  case failed.failed => exact h
  case refused.refused => exact True.intro

def readout : Machine i → Except ScanError
    (Option (Array (Positioned YamlToken) × KeyView × Array KeyView))
  | old s => .ok (some (s.tokens, viewL s.simpleKey, s.simpleKeyStack.map viewL))
  | new y => .ok (some (y.tokens.tokens.map eraseToken, viewR y.simpleKey,
      y.simpleKeyStack.map viewR))
  | failed e => .error e
  | refused => .ok none

theorem compatible : ObsCompatible (readout (i := i)) links := by
  intro m n h
  cases m <;> cases n <;> simp only [links] at h <;> try contradiction
  case old.new =>
    simp only [readout,h.live.ready.1.pair.tokens,h.live.view,h.keys]
  case failed.failed => rw [h]
  case refused.refused => rfl

theorem erased {s : ScannerState} {y : ScannerStateIx i} (h : Nested s y) :
    BehEq (scripts i) readout (old s) (new y) := by
  refine greatest_invariant (scripts i) readout links ?_ compatible (old s) (new y) h
  intro ms m n eq
  change links (ms.foldl step m) (ms.foldl step n)
  induction ms generalizing m n with
  | nil => exact eq
  | cons a ms ih => exact ih _ _ (stable m n eq a)

theorem allKeyFutures (input : String) (ms : List Op) :
    readout (i := input) (ms.foldl step (old (initL input))) =
    readout (ms.foldl step (new (initR input))) :=
  erased (Nested.start input) ms

#print axioms allKeyFutures
end CursorBridge.Future

namespace CursorBridge
variable {i : String} {s : ScannerState} {y : ScannerStateIx i}

def ReadFlag (s : ScannerState) (y : ScannerStateIx i) :=
  s.needIndentCheck = y.needIndentCheck ∨
  (y.inFlow = true ∧ Checked y s.needIndentCheck = Checked y y.needIndentCheck)

theorem Nested.docUnwind (h : Nested s y) :
    Nested (unwindIndents s (-1)) (unwindIndentsIx y (-1)) := by
  unfold unwindIndents unwindIndentsIx
  rw [(indent_eq h.live.ready.1.columns).2]
  exact h.unwindLoop _ _

theorem docFields (u : ScannerState) (n : Nat) :
    (u.advanceN n).pendingKeys = u.pendingKeys ∧
    (u.advanceN n).flowStack = u.flowStack ∧
    (u.advanceN n).simpleKey = u.simpleKey ∧
    (u.advanceN n).simpleKeyStack = u.simpleKeyStack ∧
    (u.advanceN n).explicitKeyStack = u.explicitKeyStack := by
  induction n generalizing u with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have e := ih u.advance
    have f : u.advance.pendingKeys = u.pendingKeys ∧
        u.advance.flowStack = u.flowStack ∧ u.advance.simpleKey = u.simpleKey ∧
        u.advance.simpleKeyStack = u.simpleKeyStack ∧
        u.advance.explicitKeyStack = u.explicitKeyStack := by
      unfold ScannerState.advance
      dsimp only
      repeat' split
      all_goals exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨e.1.trans f.1,e.2.1.trans f.2.1,e.2.2.1.trans f.2.2.1,
      e.2.2.2.1.trans f.2.2.2.1,e.2.2.2.2.trans f.2.2.2.2⟩

theorem Nested.docStartPair (h : Nested s y) :
    Nested (scanDocumentStart s) (scanDocumentStartIx y) := by
  have w := h.docUnwind
  obtain ⟨p,f,k,a,e⟩ := docFields (({unwindIndents s (-1) with simpleKey := {possible := false}} : ScannerState).emit .documentStart) 3
  exact ⟨⟨⟨docStart h.live.ready.1,rfl⟩,p.trans w.live.pending,rfl,rfl,f.trans w.live.stack,
      congrArg (fun v => v.possible) k,
      fun hp => by
        have no : (docL s .documentStart).simpleKey.possible = false := congrArg (fun v => v.possible) k
        exact False.elim (Bool.false_ne_true (no.symm.trans hp))⟩,
      (congrArg (Array.map viewL) a).trans w.keys,e.trans w.explicit⟩

theorem Nested.docEndPair (hn : Nested s y) :
    Outcome Nested (scanDocumentEnd s) (scanDocumentEndIx y) := by
  have h := hn.live.ready.1
  have w := hn.docUnwind
  obtain ⟨p,f,k,ks,e⟩ := docFields (({unwindIndents s (-1) with simpleKey := {possible := false}} : ScannerState).emit .documentEnd) 3
  have a := docStep h .documentEnd
  have hb : Boundary (endL s) (endR y) :=
    ⟨⟨⟨a.pair.pos.src,a.pair.pos.bound,a.pair.pos.off,a.pair.pos.line,a.pair.pos.col⟩,
      a.pair.legal,a.pair.tokens⟩,a.columns,a.flow,rfl⟩
  have done : Nested (endL s) (endR y) :=
    ⟨⟨⟨hb,rfl⟩,p.trans w.live.pending,rfl,rfl,f.trans w.live.stack,
      congrArg (fun v => v.possible) k,
      fun hp => by
        have no : (docL s .documentEnd).simpleKey.possible = false := congrArg (fun v => v.possible) k
        exact False.elim (Bool.false_ne_true (no.symm.trans hp))⟩,
      (congrArg (Array.map viewL) ks).trans w.keys,e.trans w.explicit⟩
  have eq := docSpaces hb.pair.pos hb.pair.legal (s.inputEnd - (endL s).offset + 1)
    (i.utf8ByteSize + 1) (by rw [h.pair.pos.bound,hb.pair.pos.off]; omega) (by omega)
  unfold scanDocumentEnd scanDocumentEndIx
  rw [h.dirs,h.pair.pos.line]
  split
  · rfl
  · dsimp only
    unfold endL endR docL docR at eq
    simp only [(observations eq).2.1,eq.line,eq.col]
    repeat' first | exact done | rfl | split
    all_goals grind only

theorem Nested.structuralPair (hn : Nested s y) (c : Char)
    (directive : c = '%' → s.col = 0 → atDocumentBoundary s = false →
       Outcome Nested (scanDirective s) (scanDirectiveIx y)) :
    Outcome (Opt Nested) (scanNextToken_dispatchStructural s c)
      (scanNextTokenIx_dispatchStructural y c) := by
  have h := hn.live.ready.1
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
  obtain ⟨hs,he,_⟩ := markers h.pair.pos
  unfold scanNextToken_dispatchStructural scanNextTokenIx_dispatchStructural
  simp only [← hs,← he,← h.pair.pos.col,← h.pair.pos.line,← f,← (indent_eq h.columns).1]
  split
  · rfl
  split
  · rfl
  split
  · exact hn.docStartPair
  next noStart =>
    split
    · have d := hn.docEndPair
      cases l : scanDocumentEnd s <;> cases r : scanDocumentEndIx y <;>
        simp only [l,r,Outcome] at d <;> exact d
    next noEnd =>
      split
      next yes =>
        simp at yes
        have d := directive yes.1 yes.2 (by
          simp [yes.2] at noStart noEnd
          simp [atDocumentBoundary,noStart,noEnd])
        cases l : scanDirective s <;> cases r : scanDirectiveIx y <;>
          simp only [l,r,Outcome] at d <;> exact d
      · exact True.intro

theorem prePeek {v : ScannerStateIx i} {c : Char}
    (r : scanNextTokenIx_preprocess y = .ok (some (v,c))) : v.cursor.peek? = some c := by
  have tail (w : ScannerStateIx i) (n : Nat)
      (a : afterR w n = .ok (some (v,c))) : v.cursor.peek? = some c := by
    unfold afterR at a
    split at a
    · contradiction
    · dsimp only at a
      cases p : (closeStaleExplicitKeyIx (saveSimpleKeyIx w)).peek? with
      | none => rw [p] at a; cases a
      | some d => rw [p] at a; cases a; exact p
  unfold scanNextTokenIx_preprocess at r
  split at r
  · contradiction
  · dsimp only at r
    split at r
    · cases r
    · exact tail (adjustR y.skipToContentS) y.skipToContentS.indents.size r

theorem spaceAfterChecks {c : Char} (q : scanNextTokenIx_dispatchStructural y c = .ok none)
    (p : y.cursor.peek? = some c)
    (outside : c = '[' ∨ c = '{' ∨ c = ',' → y.inFlow = false →
      y.currentIndent ≤ (y.cursor.pos.col : Int)) : FlowSpace (markR y) c := by
  intro char
  have le : y.currentIndent ≤ (y.cursor.pos.col : Int) := by
    cases f : y.inFlow with
    | false => exact outside char f
    | true =>
      apply Classical.byContradiction
      intro no
      have ge : y.currentIndent ≥ 0 := by omega
      have lo : (y.cursor.pos.col : Int) ≤ y.currentIndent := by omega
      simp [scanNextTokenIx_dispatchStructural,f,ge,lo,bind,Except.bind,throw] at q
  have inc : y.cursor.advance.pos.col = y.cursor.pos.col + 1 := by
    unfold IxCursor.peek? at p
    split at p
    next lt =>
      have e := Option.some.inj p
      rcases char with rfl | rfl | rfl <;> simp [IxCursor.advance,lt,e]
    · contradiction
  have lt : y.currentIndent < (y.cursor.advance.pos.col : Int) := by omega
  unfold markR
  split <;> exact lt

theorem Future.refusal (h : Nested s y) (c : Char)
    (l : scanNextToken_dispatchFlowIndicators s c = .ok none) :
    scanNextTokenIx_dispatchFlowIndicators y c = .ok none := by
  have obs := Future.erased h [.flow c]
  change Future.readout (i := i) (Future.step (.old s) (.flow c)) =
    Future.readout (Future.step (.new y) (.flow c)) at obs
  simp only [Future.step,l,Future.readout] at obs
  cases z : scanNextTokenIx_dispatchFlowIndicators y c with
  | error => rw [z] at obs; contradiction
  | ok w =>
    cases w with
    | none => rfl
    | some t => rw [z] at obs; injection obs with eq; contradiction

def AfterFlow (n : Nat) (s : ScannerState) (y : ScannerStateIx i) (c : Char) :=
    ((c = '-' ∨ c = '?') → BlockReads s y) ∧
    (c = ':' → isValueCandidate s = true → Outcome Boundary (scanValue s) (scanValueIx y)) ∧
    OnEmit n (scanNextToken_dispatchBlockIndicators s c) (scanNextTokenIx_dispatchBlockIndicators y c) ∧
    (scanNextToken_dispatchBlockIndicators s c = .ok none →
      scanNextToken_checkAdjacentValue s c = .ok () →
      Answers i n (do let t ← scanNextToken_dispatchContent s c; return some t)
        (do let v ← scanNextTokenIx_dispatchContent y c; return some v))

def OpenCases (n : Nat) (s : ScannerState) (y : ScannerStateIx i) : Prop :=
  ∀ (u : ScannerState) (v : ScannerStateIx i) (c : Char),
    scanNextToken_preprocess s = .ok (some (u,c)) →
    scanNextTokenIx_preprocess y = .ok (some (v,c)) →
    Nested u v →
    scanNextToken_checkDanglingNode s u = .ok () →
    scanNextToken_checkFlowValueIndent s u = .ok () →
    (c = '%' → u.col = 0 → atDocumentBoundary u = false →
       Outcome Nested (scanDirective u) (scanDirectiveIx v)) ∧
    (∀ t z, scanNextToken_dispatchStructural u c = .ok (some t) →
      scanNextTokenIx_dispatchStructural v c = .ok (some z) → ReadFlag t z) ∧
    (scanNextToken_dispatchStructural u c = .ok none →
    scanNextToken_checkNoPendingDirectives u = .ok () →
    scanNextToken_checkBareDocument u = .ok () →
    (c = '[' ∨ c = '{' ∨ c = ',' → v.inFlow = false →
      v.currentIndent ≤ (v.cursor.pos.col : Int)) ∧
    (scanNextToken_dispatchFlowIndicators (markL u) c = .ok none →
      scanNextTokenIx_dispatchFlowIndicators (markR v) c = .ok none → AfterFlow n (markL u) (markR v) c))

theorem from_openCases (input : String)
    (hash : ∀ n t (z : ScannerStateIx input), AtFuel input (n+1) t z → Loose t z →
      Guarded t)
    (rest : ∀ n t (z : ScannerStateIx input), AtFuel input (n+1) t z → Loose t z →
      OpenCases n t z) :
    scan input = project (scanIx input) ∧
    scanFiltered input = project (scanFilteredIx input) := by
  apply from_tokens input hash
  intro n t z reach loose u v c l r pair d f
  obtain ⟨directive,docFlag,plain⟩ := rest n t z reach loose u v c l r pair d f
  have structural := pair.structuralPair c directive
  refine ⟨?_,?_,?_⟩
  · intro a b no
    have k := directive a b no
    cases x : scanDirective u <;> cases y : scanDirectiveIx v <;>
      simp only [x,y,Outcome] at k <;> try contradiction
    case error.error => exact k
    case ok.ok => exact k.live.ready.1
  · intro m j a b _
    simp only [a,b,Outcome,Opt] at structural
    exact .inl ⟨structural,docFlag m j a b⟩
  · intro q p g
    have qr : scanNextTokenIx_dispatchStructural v c = .ok none := by
      cases rx : scanNextTokenIx_dispatchStructural v c with
      | error => simp [q,rx,Outcome] at structural
      | ok w => cases w <;> first | rfl | simp [q,rx,Outcome,Opt] at structural
    obtain ⟨outside,other⟩ := plain q p g
    exact ⟨spaceAfterChecks qr (prePeek r) outside,
      fun a => other a (Future.refusal pair.marked c a)⟩
#print axioms from_openCases
end CursorBridge
