import L4YAML.Proofs.Production.StreamAccum
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open StreamAccum RegisterWitness
namespace Ownership
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def seed (src : String) := (ScannerState.mk' src).emit .streamStart
def step (s : ScannerState) := (scanNextToken s).toOption.join.getD s
def first := step (seed "? ?\n: w")
def second := step first
def prep (s : ScannerState) := ((scanNextToken_preprocess s).toOption.join.getD (s,' ')).1

lemma actual (s : ScannerState) (ok : (scanNextToken s).toOption.join.isSome = true) :
    scanNextToken s = .ok (some (step s)) := by
  unfold step
  cases e : scanNextToken s with
  | error => simp [e, Except.toOption] at ok
  | ok v => cases v <;> simp [e, Except.toOption] at ok ⊢

-- The scanner keeps both questions. The live stamp after preprocessing
-- names the outer one, even though the inner one is the most recent.
lemma nested :
    scanNextToken (seed "? ?\n: w") = .ok (some first) ∧
    scanNextToken first = .ok (some second) ∧
    scanNextToken second = .ok (some (step second)) ∧
    markedCols second = [0, 2] ∧
    (prep second).peek? = some ':' ∧ (prep second).col = 0 ∧
    (prep second).explicitKeyLine ≠ none ∧ (prep second).explicitKeyCol = 0 ∧
    (scanValueClearKey (prep second)).simpleKey.possible = false ∧
    (prep second).col ∉ [2] := by
  refine ⟨actual _ ?_, actual _ ?_, actual _ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

-- These refute implications on the current *types*. They do not assert
-- that a particular proof term chose a particular disjunct.
lemma pack_does_not_refuse : ¬ (∀ sc, PackAlt sc → ExplicitValueRefused sc) := by
  intro h
  have live : second.explicitKeyLine ≠ none := by decide +kernel
  exact live (h second trivial)

lemma key_does_not_refuse : ¬ (∀ sc, KeyPackPunt sc →
    (scanNextToken sc).toOption.join.isSome = true → sc.peek? ≠ some ':') := by
  intro h
  let s := step (step (step (seed "[a]: b")))
  exact h s .noKeyContext (by unfold s; decide +kernel) (by unfold s; decide +kernel)

-- Even on this actual scanner trace, the value-chain premise alone
-- gives no information about membership at the landing.
lemma weak_chain (P : Nat → Prop) :
    (∃ ns : List Nat, ∀ k ∈ ns, P k) ∧ (prep second).col ∈ markedCols second ∧
    ¬ (∀ ns : List Nat, (∀ k ∈ ns, P k) → (prep second).col ∈ ns) := by
  have zero : (prep second).col = 0 := by decide +kernel
  have marks : markedCols second = [0,2] := by decide +kernel
  exact ⟨⟨[], fun _ h => (List.not_mem_nil h).elim⟩, by simp [zero,marks],
    fun h => List.not_mem_nil (h [] fun _ h' => (List.not_mem_nil h').elim)⟩

-- Uniform in scanner state and grammar continuation. The owner may be
-- the current entry or any enclosing entry, including after a dedent.
lemma spend {sc s : ScannerState} {k n : Nat} {ns : List Nat} {P : Nat → Prop}
    (hp : scanNextToken_preprocess sc = .ok (some (s, ':')))
    (hs : PendingKeySound.Sound sc) (hm : IndentStackMono.Mono sc)
    (hf : s.inFlow = false) (hc : s.col = k)
    (hl : s.explicitKeyLine ≠ none) (he : (s.col : Int) = s.explicitKeyCol)
    (dom : MarkedColsIn sc (n :: ns)) (own : P n) (up : ∀ v ∈ ns, P v) : P k :=
  dom.relay (frameChainCons own up) k (ValueTail.stamp_marked hp hs hm hf hc hl he)

#print axioms spend
#print axioms weak_chain
#print axioms nested
#print axioms pack_does_not_refuse
#print axioms key_does_not_refuse
end Ownership
