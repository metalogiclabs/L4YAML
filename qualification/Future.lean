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

#print axioms erased
#print axioms allKeyFutures
end CursorBridge.Future
