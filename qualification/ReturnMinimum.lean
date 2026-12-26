import ReturnLaw
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.ReturnLaw
namespace L4YAML.Tests.Guards.ReturnMinimum

/- Each pair of fit rows agrees on seven candidate predicates. These
   numbers are pinned by the executable discovery before this check. -/
def separates (m : Nat) : Prop :=
  (81 &&& m) ≠ (80 &&& m) ∧ (90 &&& m) ≠ (88 &&& m) ∧
  (113 &&& m) ≠ (117 &&& m) ∧ (74 &&& m) ≠ (66 &&& m)

lemma minimum : ∀ m : Fin 256, separates m.val ↔ (m.val &&& 15) = 15 := by
  unfold separates
  decide +kernel

def code (d : Nat) (c : Char) : Nat :=
  (if d=0 then 1 else 0) + (if d=1 then 2 else 0) +
  (if c='[' ∨ c='{' then 4 else 0) + (if c=']' ∨ c='}' then 8 else 0)

lemma decoded {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hn : scanNextToken s = .ok (some t)) :
    t.flowLevel = 0 ↔ code s.flowLevel c=1 ∨ code s.flowLevel c=10 := by
  rw [return_law hp hn]
  have hh : s.flowLevel=0 → c ≠ ']' ∧ c ≠ '}' := by
    intro hz
    have hl : (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf p).flowLevel = 0 := by
      rw [L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf_flowLevel,
        L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp, hz]
    constructor
    · intro he; subst c
      have h := GrammarBracketReplay.native_bracket_dispatch hn hp (.inr (.inl rfl))
      rcases L4YAML.Proofs.Serialization.TraceOf.StreamBridge.flow_dispatch_bracket h hl with h|h <;> cases h
    · intro he; subst c
      have h := GrammarBracketReplay.native_bracket_dispatch hn hp (.inr (.inr (.inr rfl)))
      rcases L4YAML.Proofs.Serialization.TraceOf.StreamBridge.flow_dispatch_bracket h hl with h|h <;> cases h
  unfold Reset code
  grind

#print axioms minimum
#print axioms decoded
end L4YAML.Tests.Guards.ReturnMinimum
