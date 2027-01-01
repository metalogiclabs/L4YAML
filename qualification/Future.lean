import qualification.WhiteBridge
import qualification.Invariant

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

/-- An indexed hash error is determined already. Only the legacy priority
    of diagnostics can require a reachable-state invariant. -/
def HashPriority (s : ScannerState) (y : ScannerStateIx i) : Prop :=
  ∀ d, HashSeen (withFlag y s.needIndentCheck) (L4YAML.Scanner.skipToContent s) d →
    scanNextToken s = .error (skipErrorIx y d)

theorem hashPriority (h : Loose s y) (priority : HashPriority s y)
    (bad : HashReported s (withFlag y s.needIndentCheck)) : EarlyError s y := by
  obtain ⟨d,p,seen⟩ := bad
  change skipToContentErrIx y.cursor y.inFlow y.currentIndent s.needIndentCheck = some d at p
  have q : skipToContentErrIx y.cursor y.inFlow y.currentIndent y.needIndentCheck = some d := by
    rcases h.2 with e|⟨_,e⟩
    · rwa [← e]
    · rwa [← sameError y _ _ e]
  refine ⟨_,priority d seen,?_⟩
  unfold scanNextTokenIx scanNextTokenIx_preprocess
  rw [q]
  rfl

theorem Nested.markedFuture (h : Nested s y) : Nested (markL s) (markR y) := by
  refine ⟨h.live.marked,?_,?_⟩
  all_goals
    unfold markL markR
    split <;> split <;> first | exact h.keys | exact h.explicit

def ReadFlag (s : ScannerState) (y : ScannerStateIx i) :=
  s.needIndentCheck = y.needIndentCheck ∨
  (y.inFlow = true ∧ Checked y s.needIndentCheck = Checked y y.needIndentCheck)

def OpenCases (n : Nat) (s : ScannerState) (y : ScannerStateIx i) : Prop :=
  ∀ (u : ScannerState) (v : ScannerStateIx i) (c : Char),
    scanNextToken_preprocess s = .ok (some (u,c)) →
    scanNextTokenIx_preprocess y = .ok (some (v,c)) →
    Nested u v →
    scanNextToken_checkDanglingNode s u = .ok () →
    scanNextToken_checkFlowValueIndent s u = .ok () →
    (scanNextToken_dispatchStructural u c ≠ .ok none → ObservedStep n s y) ∧
    (scanNextToken_dispatchStructural u c = .ok none →
    scanNextToken_checkNoPendingDirectives u = .ok () →
    scanNextToken_checkBareDocument u = .ok () →
    (∀ t z, scanNextToken_dispatchFlowIndicators (markL u) c = .ok (some t) →
      scanNextTokenIx_dispatchFlowIndicators (markR v) c = .ok (some z) → ReadFlag t z) ∧
    (scanNextToken_dispatchFlowIndicators (markL u) c = .ok none →
      scanNextTokenIx_dispatchFlowIndicators (markR v) c = .ok none → ObservedStep n s y))

theorem quietStructure (h : Boundary s y) (c : Char)
    (q : scanNextToken_dispatchStructural s c = .ok none) :
    scanNextTokenIx_dispatchStructural y c = .ok none := by
  have f : s.inFlow = y.inFlow := by simp only [ScannerState.inFlow,ScannerStateIx.inFlow,h.flow]
  obtain ⟨hs,he,_⟩ := markers h.pair.pos
  unfold scanNextToken_dispatchStructural at q
  unfold scanNextTokenIx_dispatchStructural
  simp only [← hs,← he,← h.pair.pos.col,← h.pair.pos.line,← f,← (indent_eq h.columns).1]
  split
  next yes => rw [ite_eq_left yes] at q; contradiction
  next no =>
    rw [ite_eq_right no] at q
    split
    next yes => rw [ite_eq_left yes] at q; contradiction
    next no2 =>
      rw [ite_eq_right no2] at q
      split
      next yes => rw [ite_eq_left yes] at q; simp [pure,Except.pure] at q
      next no3 =>
        rw [ite_eq_right no3] at q
        split
        next yes =>
          rw [ite_eq_left yes] at q
          cases e : scanDocumentEnd s <;> rw [e] at q <;> simp [bind,Except.bind,pure,Except.pure] at q
        next no4 =>
          rw [ite_eq_right no4] at q
          split
          next yes =>
            rw [ite_eq_left yes] at q
            cases e : scanDirective s <;> rw [e] at q <;> simp [bind,Except.bind,pure,Except.pure] at q
          · rfl

set_option maxHeartbeats 1200000 in
theorem narrow (n : Nat) (h : Loose s y) (remaining : OpenCases n s y) :
    Landed n s y := by
  intro u v c l r pair d f
  obtain ⟨structural,plain⟩ := remaining u v c l r pair d f
  by_cases q : scanNextToken_dispatchStructural u c = .ok none
  · have b := pair.live.ready.1
    have qr := quietStructure b c q
    obtain ⟨hd,hf⟩ := landing h.1.live.ready.1 u v pair.live.ready.2
    obtain ⟨hn,hb,_⟩ := guards b pair.live.ready.2 c
    cases p : scanNextToken_checkNoPendingDirectives u with
    | error e =>
      left
      refine ⟨e,?_,?_⟩
      · simp only [scanNextToken,l,d,f,q,p,bind,Except.bind]
      · simp only [scanNextTokenIx,r,← hd,← hf,d,f,qr,← hn,p,bind,Except.bind]
    | ok a =>
      cases a
      cases g : scanNextToken_checkBareDocument u with
      | error e =>
        left
        refine ⟨e,?_,?_⟩
        · simp only [scanNextToken,l,d,f,q,p,g,bind,Except.bind]
        · simp only [scanNextTokenIx,r,← hd,← hf,d,f,qr,← hn,p,← hb,g,bind,Except.bind]
      | ok a =>
        cases a
        obtain ⟨flag,other⟩ := plain q p g
        have obs := Future.erased pair.markedFuture [.flow c]
        change Future.readout (i := i) (Future.step (.old (markL u)) (.flow c)) =
          Future.readout (Future.step (.new (markR v)) (.flow c)) at obs
        simp only [Future.step] at obs
        cases a : scanNextToken_dispatchFlowIndicators (markL u) c <;>
          cases z : scanNextTokenIx_dispatchFlowIndicators (markR v) c <;>
          simp only [a,z,Future.readout] at obs
        case error.ok e x => cases x <;> contradiction
        case ok.error x e => cases x <;> contradiction
        case error.error e j =>
          injection obs with eq
          subst j
          unfold markL at a
          unfold markR at z
          left
          refine ⟨e,?_,?_⟩
          · simp only [scanNextToken,l,d,f,q,p,g,a,bind,Except.bind]
          · simp only [scanNextTokenIx,r,← hd,← hf,d,f,qr,← hn,p,← hb,g,z,bind,Except.bind]
        case ok.ok x w =>
          cases x <;> cases w <;> simp only [Future.readout] at obs <;> try contradiction
          case none.none => exact other a z
          case some.some t k =>
            have flow := pair.markedFuture.flowDispatch c
            simp only [a,z,Outcome,Opt] at flow
            have read := flag t k a z
            unfold markL at a
            unfold markR at z
            refine .inr (.inr (.inr ⟨t,k,?_,?_,.inl ⟨flow,read⟩⟩))
            · simp only [scanNextToken,l,d,f,q,p,g,a,bind,Except.bind,pure,Except.pure]
            · simp only [scanNextTokenIx,r,← hd,← hf,d,f,qr,← hn,p,← hb,g,z,bind,Except.bind,pure,Except.pure]
  · exact structural q

theorem from_openCases (input : String)
    (hash : ∀ n t (z : ScannerStateIx input), AtFuel input (n+1) t z → Loose t z →
      HashPriority t z)
    (rest : ∀ n t (z : ScannerStateIx input), AtFuel input (n+1) t z → Loose t z →
      OpenCases n t z) :
    scan input = project (scanIx input) ∧
    scanFiltered input = project (scanFilteredIx input) :=
  from_landed input (fun n t z hr h => hashPriority h (hash n t z hr h))
    (fun n t z hr h => narrow n h (rest n t z hr h))
#print axioms from_openCases
end CursorBridge
