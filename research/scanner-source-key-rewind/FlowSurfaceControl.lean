import TracePrefixFixture
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
namespace FlowSurfaceControl
lemma pairEmptySeq (n : Nat) (c : YamlContext) (rest : List Char) (col : Nat) :
    TFlowContent n c ⟨'['::']'::rest,col⟩ ⟨rest,col+2⟩ [] ∧
    SFlowContent n c ⟨'['::']'::rest,col⟩ ⟨rest,col+2⟩ :=
  ⟨.flowSeq _ _ _ _ _ (.empty _ _ _ _ _ _ (.mk _ _) (.none _) (.mk _ _)),
   .flowSeq _ _ _ _ (.empty _ _ _ _ _ _ (.mk _ _) (.none _) (.mk _ _))⟩
lemma pairEmptyMap (n : Nat) (c : YamlContext) (rest : List Char) (col : Nat) :
    TFlowContent n c ⟨'{'::'}'::rest,col⟩ ⟨rest,col+2⟩ [] ∧
    SFlowContent n c ⟨'{'::'}'::rest,col⟩ ⟨rest,col+2⟩ :=
  ⟨.flowMap _ _ _ _ _ (.empty _ _ _ _ _ _ (.mk _ _) (.none _) (.mk _ _)),
   .flowMap _ _ _ _ (.empty _ _ _ _ _ _ (.mk _ _) (.none _) (.mk _ _))⟩
example := pairEmptySeq 0 .flowOut [] 0
example := pairEmptySeq 1 .flowIn ['\n'] 1
example := pairEmptySeq 2 .flowKey [':','x'] 2
example := pairEmptyMap 0 .flowOut [] 0
example := pairEmptyMap 1 .flowIn ['\n'] 1
example := pairEmptyMap 2 .flowKey [':','x'] 2
open TracePrefixFixture
example : TFlowNode 0 .flowOut aliasAt aliasEnd [.useAlias "a"] ∧ SFlowNode 0 .flowOut aliasAt aliasEnd :=
  ⟨.alias _ _ _ _ _ aliasLeaf,.alias _ _ _ _ aliasSyntax⟩
example : TFlowNode 1 .flowIn anchorAt anchorEnd [.defineAnchor "a"] ∧ SFlowNode 1 .flowIn anchorAt anchorEnd := by
  constructor
  · simpa using TFlowNode.propsEmpty 1 .flowIn anchorAt anchorEnd [.defineAnchor "a"]
      (.anchorFirst _ _ _ _ _ anchorLeaf (.none _))
  · exact .propsEmpty _ _ _ _ (.anchorFirst _ _ _ _ _ anchorSyntax (.none _))
example : TFlowNode 2 .flowKey tagAt tagEnd [.useTag "!"] ∧ SFlowNode 2 .flowKey tagAt tagEnd := by
  constructor
  · simpa using TFlowNode.propsEmpty 2 .flowKey tagAt tagEnd [.useTag "!"]
      (.tagFirst _ _ _ _ _ tagLeaf (.none _))
  · exact .propsEmpty _ _ _ _ (.tagFirst _ _ _ _ _ tagSyntax (.none _))
end FlowSurfaceControl
