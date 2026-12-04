import L4YAML.Proofs.Production.StreamAccum
open L4YAML L4YAML.Surface L4YAML.Proofs L4YAML.Proofs.StreamAccum
namespace FlowReturns

variable {start slot br e land i p : SurfPos} {n k : Nat}
variable (held : KeyReturns start slot k)
variable (fill : ∀ endPos, SFlowContent n .flowOut br endPos →
  ∀ m, SSLComments endPos m → SBlockIndented k .blockOut slot m)
variable (c : SFlowContent n .flowOut br e) (ws : SSLComments e land)
variable (ind : SIndent k land i) (tok : GLit ':' i p)

theorem exactColumns (w : Nat) :
    (FlowKeyFinish.fromKey held fill e c ws ind tok).cols w = held.cols w := by
  simp [FlowKeyFinish.fromKey, KeyReturns.complete, ReturnColumns.map]

include fill c ws ind tok in
theorem paysEverySavedColumn (w x : Nat) (mem : x ∈ held.cols w) :
    ∀ v, SBlockIndented k .blockOut p v → ∀ z, SCompactMapTail w v z →
      ExplValueLine start x z :=
  (FlowKeyFinish.fromKey held fill e c ws ind tok).pay w x
    ((exactColumns held fill c ws ind tok w).symm ▸ mem)

theorem decoratedExactColumns
    (makeNode : ∀ endPos, SFlowContent (k+1) .flowOut br endPos →
      ∀ m, SSLComments endPos m → SBlockNode (k+1) .blockIn slot m)
    (input : SFlowContent (k+1) .flowOut br e) (w : Nat) :
    (FlowKeyFinish.fromProperty held makeNode e input ws ind tok).cols w = held.cols w := by
  simp [FlowKeyFinish.fromProperty, FlowKeyFinish.fromKey, KeyReturns.complete, ReturnColumns.map]

theorem eraseOnlyReturn (w : Nat) (x : Nat) (mem : x ∈ held.cols w) :
    x ∈ (FlowKeyFinish.fromKey held fill e c ws ind tok).cols w ∧
    x ∉ (FlowKeyFinish.empty (start := start) e c ws ind tok).cols w := by
  exact ⟨(exactColumns held fill c ws ind tok w).symm ▸ mem, List.not_mem_nil⟩

#print axioms paysEverySavedColumn
#print axioms decoratedExactColumns
#print axioms eraseOnlyReturn
end FlowReturns
