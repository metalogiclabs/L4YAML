module
public import AcceptedFlowClose
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Scanner
lemma FlowClosePath.unique {before left right : ScannerState}
    (a : FlowClosePath before left) (b : FlowClosePath before right) : left = right := by
  induction a generalizing right with
  | close step zero =>
    cases b with
    | close other _ => exact Option.some.inj (Except.ok.inj (step.symm.trans other))
    | step other positive rest =>
      have same := Option.some.inj (Except.ok.inj (step.symm.trans other))
      rw [← same] at positive
      omega
  | step step positive rest ih =>
    cases b with
    | close other zero =>
      have same := Option.some.inj (Except.ok.inj (step.symm.trans other))
      rw [← same] at zero
      omega
    | step other nextPositive path =>
      have same := Option.some.inj (Except.ok.inj (step.symm.trans other))
      subst same
      exact ih path
end L4YAML.Proofs.Serialization.TraceOf
end
