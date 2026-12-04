import FlowSeqExample
import FlowMapExample
open L4YAML L4YAML.Surface L4YAML.Proofs L4YAML.Proofs.StreamAccum

namespace R2Counterexample
theorem atAllMappingEndpoints {start value land : SurfPos} {n k x : Nat}
    (original : ValueReturns start value n) (member : x ∈ original.cols k)
    (completed : SBlockIndented n .blockOut value land) :
    ∀ z, SCompactMapTail k land z → ExplValueLine start x z :=
  original.pay k x member land completed

end R2Counterexample

namespace FlowSeqExample
theorem universalAtReturnedMapping :
    ∀ z, SCompactMapTail 2 (pos sibling 0) z → ExplValueLine start 0 z := by
  have blank : SBlockIndented 6 .blockIn dslot (pos sibling 0) := .empty _ _ _ _ (newline sibling 7)
  have filled : SBlockIndented 4 .blockOut value4 (pos sibling 0) := slotLandedSeq (by decide : 4 ≤ 6) (newline dash 5)
    (NodeProduction.SBlockSeqEntries_of_compactTail (indent6 ("-\n" ++ sibling)) (.mk _ _) newlineSafe blank (.nil _ _))
  exact R2Counterexample.atAllMappingEndpoints received fullAndErased.2.1 filled
theorem strictStoredImpossible (negative : ¬ ∀ z,
    SCompactMapTail 2 (pos sibling 0) z → ExplValueLine start 0 z) : False :=
  negative universalAtReturnedMapping
#print axioms strictStoredImpossible
end FlowSeqExample

namespace FlowMapExample
theorem universalAtReturnedMapping :
    ∀ z, SCompactMapTail 2 (pos sibling 0) z → ExplValueLine start 0 z := by
  have blank : SBlockIndented 6 .blockIn dslot (pos sibling 0) := .empty _ _ _ _ (newline sibling 7)
  have filled : SBlockIndented 4 .blockOut value4 (pos sibling 0) := slotLandedSeq (by decide : 4 ≤ 6) (newline dash 5)
    (NodeProduction.SBlockSeqEntries_of_compactTail (indent6 ("-\n" ++ sibling)) (.mk _ _) newlineSafe blank (.nil _ _))
  exact R2Counterexample.atAllMappingEndpoints received fullAndErased.2.1 filled
theorem strictStoredImpossible (negative : ¬ ∀ z,
    SCompactMapTail 2 (pos sibling 0) z → ExplValueLine start 0 z) : False :=
  negative universalAtReturnedMapping
#print axioms strictStoredImpossible
end FlowMapExample
