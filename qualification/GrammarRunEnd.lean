import GrammarSiblingTermination
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.BareDocumentAtStep
namespace L4YAML.Tests.Guards.GrammarRunEnd

/-- Arbitrary placeholder gaps are transparent to both native property readers. -/
def Barrier (ts : Array (Positioned YamlToken)) (i : Nat) : Prop :=
  ∀ j, prevRealIdx? ts i = some j → ts[j]!.val.isNodeProperty=false

lemma barrier_loops {ts : Array (Positioned YamlToken)} {i : Nat} (h : Barrier ts i) :
    (propsBlockScanLoop ts i).2.2=none ∧ propsBlockLineCrossLoop ts i=none := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    by_cases hp : (ts[i]!.val == .placeholder)=true
    · have hb : Barrier ts i := by
        intro j hj
        exact h j (by simp [prevRealIdx?,hp,hj])
      simpa only [propsBlockScanLoop,propsBlockLineCrossLoop,hp,if_true] using ih hb
    · have hn := h i (by simp [prevRealIdx?,hp])
      simp [propsBlockScanLoop,propsBlockLineCrossLoop,hp,hn]

def Clear (s : ScannerState) (pos : YamlPos) : Prop :=
  ∀ e ∈ s.indents, e.column ≠ (pos.col:Int)

lemma clear_any {s : ScannerState} {p : YamlPos} (h : Clear s p) :
    s.indents.any (fun e => e.column == (p.col:Int)) = false := by
  cases ha : s.indents.any (fun e => e.column == (p.col:Int)) with
  | false => rfl
  | true =>
    obtain ⟨e,hm,he⟩ := Array.any_eq_true.mp ha
    exact (h _ (Array.getElem_mem hm) (eq_of_beq he)).elim

theorem end_checks {s : ScannerState} (h : danglingNodePos? s=none) :
    (∀ p, Ok false (scanNextToken_checkDanglingNode s p)) ∧
    Ok false (scanLoop_checkDanglingNode s) := by
  constructor
  · intro p
    constructor
    intro e he
    simp [scanNextToken_checkDanglingNode,h] at he
  · constructor
    intro e he
    simp [scanLoop_checkDanglingNode,h] at he

/-- A body without preceding properties needs only its own column,
regardless of how many placeholders intervene or where scanning stops. -/
theorem body_end {s : ScannerState} {i : Nat}
    (hi : prevRealIdx? s.tokens s.tokens.size=some i)
    (hn : s.tokens[i]!.val.isNodeProperty=false)
    (hb : s.tokens[i]!.val.isNodeBody=true)
    (h : Barrier s.tokens i) (hc : Clear s s.tokens[i]!.pos) :
    danglingNodePos? s=none := by
  obtain ⟨hx,hl⟩ := barrier_loops h
  cases hp : prevRealIdx? s.tokens i with
  | none =>
    simp [danglingNodePos?,trailingNodeRun?,hi,hn,hb,hp,clear_any hc,
      crossedPropsExcessPos?,crossedPropsExcessIdx?,hx,runLineCrossDanglingPos?,runLineCrossPos?,hl]
  | some j =>
    have hj := h j hp
    simp [danglingNodePos?,trailingNodeRun?,hi,hn,hb,hp,hj,clear_any hc,
      crossedPropsExcessPos?,crossedPropsExcessIdx?,hx,runLineCrossDanglingPos?,runLineCrossPos?,hl]

/-- A flow close is checked at its opener. An offered slot exempts the
opener even at a frame column, exactly as in the native scanner. -/
theorem flow_end {s : ScannerState} {i o : Nat}
    (hi : prevRealIdx? s.tokens s.tokens.size=some i)
    (hn : s.tokens[i]!.val.isNodeProperty=false)
    (hb : s.tokens[i]!.val.isNodeBody=false)
    (hf : s.tokens[i]!.val.isFlowClose=true)
    (ho : flowOpenIdx? s.tokens i=some o)
    (h : Barrier s.tokens o)
    (hs : Clear s s.tokens[o]!.pos ∨
      (∃ j, prevRealIdx? s.tokens o=some j ∧ s.tokens[j]!.val.offersNodeSlot=true ∧
        s.tokens[o]!.val.isNodeBody=false ∧ s.tokens[o]!.val.isNodeProperty=false)) :
    danglingNodePos? s=none := by
  obtain ⟨hx,hl⟩ := barrier_loops h
  have ht : propsRunStart s.tokens o=o := by
    unfold propsRunStart
    cases hp : prevRealIdx? s.tokens o with
    | none => rfl
    | some j => simp [h j hp]
  rcases hs with hc|⟨j,hj,hslot,hbody,hprop⟩
  · simp [danglingNodePos?,trailingNodeRun?,hi,hn,hb,hf,ho,ht,clear_any hc,
      crossedPropsExcessPos?,crossedPropsExcessIdx?,hx,runLineCrossDanglingPos?,runLineCrossPos?,hl]
  · simp [danglingNodePos?,trailingNodeRun?,hi,hn,hb,hf,ho,ht,hj,hslot,hbody,hprop]

#print axioms body_end
#print axioms flow_end
#print axioms end_checks
end L4YAML.Tests.Guards.GrammarRunEnd
