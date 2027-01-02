import qualification.Future
open L4YAML L4YAML.Scanner L4YAML.Scanner.Indexed
open L4YAML.Scanner.Indexed.ScannerStateIx
open ScannerFuture ScannerFuture.BehaviouralCongruence

namespace CursorBridge.AnchorObservation
abbrev Names := Array String
def look (xs : Names) (a : String) : Bool := xs.any (· == a)
def SameNames (xs ys : Names) := ∀ a, look xs a = look ys a

inductive Event where
  | declare (name : String)
  | reset
  | query (name : String)

structure Memory where
  names : Names
  verdict : Option Bool

def step (m : Memory) : Event → Memory
  | .declare a => ⟨m.names.push a, none⟩
  | .reset => ⟨#[], none⟩
  | .query a => ⟨m.names, some (look m.names a)⟩

def scripts : ActionMonoid (List Event) Memory where
  one := []
  mul a b := b ++ a
  act a s := a.foldl step s
  one_mul := List.append_nil
  mul_one := List.nil_append
  mul_assoc a b c := (List.append_assoc c b a).symm
  one_act _ := rfl
  mul_act _ _ _ := List.foldl_append

def R (x y : Memory) := SameNames x.names y.names ∧ x.verdict = y.verdict

lemma update {xs ys : Names} (h : SameNames xs ys) (a : String) :
    SameNames (xs.push a) (ys.push a) := by
  intro b
  have hb := h b
  unfold look at hb ⊢
  simp only [Array.any_push, hb]

lemma stable : Invariant scripts R := by
  intro es x y h
  change R (es.foldl step x) (es.foldl step y)
  induction es generalizing x y with
  | nil => exact h
  | cons e es ih =>
    apply ih
    cases e with
    | declare name => exact ⟨update h.1 name, rfl⟩
    | reset => exact ⟨fun _ => rfl, rfl⟩
    | query name => exact ⟨h.1, congrArg some (h.1 name)⟩

lemma exact_history (x y : Memory) : BehEq scripts Memory.verdict x y ↔ R x y := by
  constructor
  · intro h
    refine ⟨fun a => ?_, h []⟩
    exact Option.some.inj (h [.query a])
  · exact greatest_invariant scripts Memory.verdict R stable (fun _ _ h => h.2) x y

lemma necessary {α : Type} (summarize : Names → α)
    (safe : ∀ x y, summarize x = summarize y →
      BehEq scripts Memory.verdict ⟨x, none⟩ ⟨y, none⟩)
    {x y} (h : summarize x = summarize y) : SameNames x y :=
  ((exact_history _ _).mp (safe x y h)).1

-- Actual scanner states. This deliberately changes only the right history.
def left := initL "*a"
def right : ScannerStateIx "*a" := {initR "*a" with definedAnchors := #["a"]}

lemma collision : Nested left right := by
  have h := Nested.start "*a"
  exact ⟨⟨⟨⟨⟨h.live.ready.1.pair.pos,h.live.ready.1.pair.legal,
    h.live.ready.1.pair.tokens⟩,h.live.ready.1.columns,h.live.ready.1.flow,
    h.live.ready.1.dirs⟩,h.live.ready.2⟩,h.live.pending,h.live.line,h.live.col,
    h.live.stack,h.live.poss,h.live.saved⟩,h.keys,h.explicit⟩

lemma separated : (scanNextToken left).isOk = false ∧
    (scanNextTokenIx right).isOk = true := by native_decide

lemma unrestricted_false :
    ¬ (∀ (i : String) (s : ScannerState) (v : ScannerStateIx i), Nested s v →
      (scanNextToken s).isOk = (scanNextTokenIx v).isOk) := by
  intro h
  have e := h "*a" left right collision
  rw [separated.1,separated.2] at e
  contradiction

#guard !(scanNextTokenIx (initR "*a")).isOk
#guard (scanNextToken {left with definedAnchors := #["a"]}).isOk

#print axioms update
#print axioms stable
#print axioms exact_history
#print axioms necessary
#print axioms collision
#print axioms separated
#print axioms unrestricted_false
end CursorBridge.AnchorObservation
