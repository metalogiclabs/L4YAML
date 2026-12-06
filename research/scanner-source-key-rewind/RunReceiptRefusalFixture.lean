import RunReceiptAdversarial
set_option maxRecDepth 10000
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
namespace RunReceiptRefusalFixture

def input := "-\n[a]: b\n"
lemma reached : (prefixAt input 2).isSome := by native_decide
def state : ScannerState := (prefixAt input 2).get reached
lemma inFlow : state.flowLevel > 0 := by native_decide
lemma actualRefusal : refusesWithin 10 state = true := by native_decide

/-- Unlike a failure at one scanLoop fuel, this excludes a successful
    suffix at every fuel and for every final token array. -/
lemma no_receipt (tokens : Array (Positioned YamlToken)) : ¬ RunReceipt tokens state := by
  intro receipt
  have noRefusal := receipt.no_refusal 10
  rw [actualRefusal] at noRefusal
  contradiction

#print axioms no_receipt
end RunReceiptRefusalFixture
