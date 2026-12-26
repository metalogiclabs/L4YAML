import ReturnMinimum
import ReturnInduction
open L4YAML L4YAML.Scanner L4YAML.Tests.Guards.ReturnMinimum
open L4YAML.Tests.Guards.ReturnInduction L4YAML.Tests.Guards.GrammarOwnedUntil
namespace L4YAML.Tests.Guards.ReturnSynthesis
lemma learned {i : String} {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hn : scanNextToken s=.ok (some t)) :
    Active i t ↔ (code s.flowLevel c = 1 ∨ code s.flowLevel c = 10) ∨ ∃ e, OwnedUntil i t e := by
  unfold Active
  rw [decoded hp hn]
#print axioms learned
end L4YAML.Tests.Guards.ReturnSynthesis
