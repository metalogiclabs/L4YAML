module
public import L4YAML.Proofs.Serialization.TraceOf.Node
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed

/-- Forget only the assurance annotation; preserve the exact source span,
    context and indentation index of the already constructed grammar. -/
lemma TCNsProperties.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
    (properties : TCNsProperties n c s e ev) : SCNsProperties n c s e := by
  cases properties with
  | tagFirst s middle e ev1 ev2 tag optional =>
    refine .tagFirst _ _ _ _ _ tag.1 ?_
    cases optional with
    | none => exact .none _
    | some a b events pair =>
      cases pair with
      | mk a middle b e1 e2 separation anchor =>
        exact .some _ _ (.mk _ _ _ separation.1 anchor.1)
  | anchorFirst s middle e ev1 ev2 anchor optional =>
    refine .anchorFirst _ _ _ _ _ anchor.1 ?_
    cases optional with
    | none => exact .none _
    | some a b events pair =>
      cases pair with
      | mk a middle b e1 e2 separation tag =>
        exact .some _ _ (.mk _ _ _ separation.1 tag.1)

mutual
  lemma TFlowNode.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
      (derivation : TFlowNode n c s e ev) : SFlowNode n c s e :=
    match derivation with
    | .alias _ _ _ _ _ part0 =>
      SFlowNode.alias _ _ _ _ part0.1
    | .content _ _ _ _ _ part0 =>
      SFlowNode.content _ _ _ _ (TFlowContent.to_surface part0)
    | .propsContent _ _ _ _ _ _ _ _ part0 part1 part2 =>
      SFlowNode.propsContent _ _ _ _ _ _ (TCNsProperties.to_surface part0) part1 (TFlowContent.to_surface part2)
    | .propsEmpty _ _ _ _ _ part0 =>
      SFlowNode.propsEmpty _ _ _ _ (TCNsProperties.to_surface part0)
  termination_by structural derivation

  lemma TFlowContent.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
      (derivation : TFlowContent n c s e ev) : SFlowContent n c s e :=
    match derivation with
    | .plain _ _ _ _ part0 =>
      SFlowContent.plain _ _ _ _ part0
    | .flowSeq _ _ _ _ _ part0 =>
      SFlowContent.flowSeq _ _ _ _ (TFlowSequence.to_surface part0)
    | .flowMap _ _ _ _ _ part0 =>
      SFlowContent.flowMap _ _ _ _ (TFlowMapping.to_surface part0)
    | .singleQ _ _ _ _ part0 =>
      SFlowContent.singleQ _ _ _ _ part0
    | .doubleQ _ _ _ _ part0 =>
      SFlowContent.doubleQ _ _ _ _ part0
  termination_by structural derivation

  lemma TCFlowJsonContent.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
      (derivation : TCFlowJsonContent n c s e ev) : SCFlowJsonContent n c s e :=
    match derivation with
    | .flowSeq _ _ _ _ _ part0 =>
      SCFlowJsonContent.flowSeq _ _ _ _ (TFlowSequence.to_surface part0)
    | .flowMap _ _ _ _ _ part0 =>
      SCFlowJsonContent.flowMap _ _ _ _ (TFlowMapping.to_surface part0)
    | .singleQ _ _ _ _ part0 =>
      SCFlowJsonContent.singleQ _ _ _ _ part0
    | .doubleQ _ _ _ _ part0 =>
      SCFlowJsonContent.doubleQ _ _ _ _ part0
  termination_by structural derivation

  lemma TCFlowJsonNode.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
      (derivation : TCFlowJsonNode n c s e ev) : SCFlowJsonNode n c s e :=
    match derivation with
    | .content _ _ _ _ _ part0 =>
      SCFlowJsonNode.content _ _ _ _ (TCFlowJsonContent.to_surface part0)
    | .propsContent _ _ _ _ _ _ _ _ part0 part1 part2 =>
      SCFlowJsonNode.propsContent _ _ _ _ _ _ (TCNsProperties.to_surface part0) part1 (TCFlowJsonContent.to_surface part2)
  termination_by structural derivation

  lemma TFlowSequence.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
      (derivation : TFlowSequence n c s e ev) : SFlowSequence n c s e :=
    match derivation with
    | .empty _ _ _ _ _ _ part0 part1 part2 =>
      SFlowSequence.empty _ _ _ _ _ _ part0 part1 part2
    | .nonempty _ _ _ _ _ _ _ _ part0 part1 part2 part3 =>
      SFlowSequence.nonempty _ _ _ _ _ _ _ part0 part1 (TFlowSeqEntries.to_surface part2) part3
  termination_by structural derivation

  lemma TFlowSeqEntries.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
      (derivation : TFlowSeqEntries n c s e ev) : SFlowSeqEntries n c s e :=
    match derivation with
    | .single _ _ _ _ _ _ part0 part1 =>
      SFlowSeqEntries.single _ _ _ _ _ (TFlowSeqEntry.to_surface part0) part1
    | .consMore _ _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 =>
      SFlowSeqEntries.consMore _ _ _ _ _ _ _ _ (TFlowSeqEntry.to_surface part0) part1 part2 part3 (TFlowSeqEntries.to_surface part4)
    | .consEnd _ _ _ _ _ _ _ _ part0 part1 part2 part3 =>
      SFlowSeqEntries.consEnd _ _ _ _ _ _ _ (TFlowSeqEntry.to_surface part0) part1 part2 part3
  termination_by structural derivation

  lemma TFlowSeqEntry.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
      (derivation : TFlowSeqEntry n c s e ev) : SFlowSeqEntry n c s e :=
    match derivation with
    | .node _ _ _ _ _ part0 =>
      SFlowSeqEntry.node _ _ _ _ (TFlowNode.to_surface part0)
    | .pairValue _ _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 =>
      SFlowSeqEntry.pairValue _ _ _ _ _ _ _ _ (TFlowNode.to_surface part0) part1 part2 part3 (TFlowNode.to_surface part4)
    | .pairEmpty _ _ _ _ _ _ _ part0 part1 part2 =>
      SFlowSeqEntry.pairEmpty _ _ _ _ _ _ (TFlowNode.to_surface part0) part1 part2
    | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 =>
      SFlowSeqEntry.pairJsonAdjacentValue _ _ _ _ _ _ _ _ (TCFlowJsonNode.to_surface part0) part1 part2 part3 (TFlowNode.to_surface part4)
    | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 part5 part6 =>
      SFlowSeqEntry.explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ part0 part1 (TCFlowJsonNode.to_surface part2) part3 part4 part5 (TFlowNode.to_surface part6)
    | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 part5 part6 =>
      SFlowSeqEntry.explicitPairValue _ _ _ _ _ _ _ _ _ _ part0 part1 (TFlowNode.to_surface part2) part3 part4 part5 (TFlowNode.to_surface part6)
    | .explicitPairEmpty _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 =>
      SFlowSeqEntry.explicitPairEmpty _ _ _ _ _ _ _ _ part0 part1 (TFlowNode.to_surface part2) part3 part4
    | .explicitPairKeyOnly _ _ _ _ _ _ _ part0 part1 part2 =>
      SFlowSeqEntry.explicitPairKeyOnly _ _ _ _ _ _ part0 part1 (TFlowNode.to_surface part2)
    | .explicitPairEmptyNodes _ _ _ _ _ part0 part1 =>
      SFlowSeqEntry.explicitPairEmptyNodes _ _ _ _ _ part0 part1
    | .emptyKeyValue _ _ _ _ _ _ _ part0 part1 part2 =>
      SFlowSeqEntry.emptyKeyValue _ _ _ _ _ _ part0 part1 (TFlowNode.to_surface part2)
    | .emptyKeyEmpty _ _ _ _ part0 =>
      SFlowSeqEntry.emptyKeyEmpty _ _ _ _ part0
    | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 =>
      SFlowSeqEntry.explicitEmptyKeyValue _ _ _ _ _ _ _ _ part0 part1 part2 part3 (TFlowNode.to_surface part4)
    | .explicitEmptyKeyEmpty _ _ _ _ _ _ part0 part1 part2 =>
      SFlowSeqEntry.explicitEmptyKeyEmpty _ _ _ _ _ _ part0 part1 part2
  termination_by structural derivation

  lemma TFlowMapping.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
      (derivation : TFlowMapping n c s e ev) : SFlowMapping n c s e :=
    match derivation with
    | .empty _ _ _ _ _ _ part0 part1 part2 =>
      SFlowMapping.empty _ _ _ _ _ _ part0 part1 part2
    | .nonempty _ _ _ _ _ _ _ _ part0 part1 part2 part3 =>
      SFlowMapping.nonempty _ _ _ _ _ _ _ part0 part1 (TFlowMapEntries.to_surface part2) part3
  termination_by structural derivation

  lemma TFlowMapEntries.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
      (derivation : TFlowMapEntries n c s e ev) : SFlowMapEntries n c s e :=
    match derivation with
    | .single _ _ _ _ _ _ part0 part1 =>
      SFlowMapEntries.single _ _ _ _ _ (TFlowMapEntry.to_surface part0) part1
    | .consMore _ _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 =>
      SFlowMapEntries.consMore _ _ _ _ _ _ _ _ (TFlowMapEntry.to_surface part0) part1 part2 part3 (TFlowMapEntries.to_surface part4)
    | .consEnd _ _ _ _ _ _ _ _ part0 part1 part2 part3 =>
      SFlowMapEntries.consEnd _ _ _ _ _ _ _ (TFlowMapEntry.to_surface part0) part1 part2 part3
  termination_by structural derivation

  lemma TFlowMapEntry.to_surface {n : Nat} {c : YamlContext} {s e : SurfPos} {ev : List Event}
      (derivation : TFlowMapEntry n c s e ev) : SFlowMapEntry n c s e :=
    match derivation with
    | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 part5 part6 =>
      SFlowMapEntry.explicitValue _ _ _ _ _ _ _ _ _ _ part0 part1 (TFlowNode.to_surface part2) part3 part4 part5 (TFlowNode.to_surface part6)
    | .explicitEmpty _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 =>
      SFlowMapEntry.explicitEmpty _ _ _ _ _ _ _ _ part0 part1 (TFlowNode.to_surface part2) part3 part4
    | .explicitKeyOnly _ _ _ _ _ _ _ part0 part1 part2 =>
      SFlowMapEntry.explicitKeyOnly _ _ _ _ _ _ part0 part1 (TFlowNode.to_surface part2)
    | .implicitValue _ _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 =>
      SFlowMapEntry.implicitValue _ _ _ _ _ _ _ _ (TFlowNode.to_surface part0) part1 part2 part3 (TFlowNode.to_surface part4)
    | .implicitEmpty _ _ _ _ _ _ _ part0 part1 part2 =>
      SFlowMapEntry.implicitEmpty _ _ _ _ _ _ (TFlowNode.to_surface part0) part1 part2
    | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 =>
      SFlowMapEntry.jsonKeyAdjacentValue _ _ _ _ _ _ _ _ (TCFlowJsonNode.to_surface part0) part1 part2 part3 (TFlowNode.to_surface part4)
    | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 part5 part6 =>
      SFlowMapEntry.explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ part0 part1 (TCFlowJsonNode.to_surface part2) part3 part4 part5 (TFlowNode.to_surface part6)
    | .bareKey _ _ _ _ _ part0 =>
      SFlowMapEntry.bareKey _ _ _ _ (TFlowNode.to_surface part0)
    | .emptyKeyValue _ _ _ _ _ _ _ part0 part1 part2 =>
      SFlowMapEntry.emptyKeyValue _ _ _ _ _ _ part0 part1 (TFlowNode.to_surface part2)
    | .emptyKeyEmpty _ _ _ _ part0 =>
      SFlowMapEntry.emptyKeyEmpty _ _ _ _ part0
    | .explicitEmptyNodes _ _ _ _ _ part0 part1 =>
      SFlowMapEntry.explicitEmptyNodes _ _ _ _ _ part0 part1
    | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ part0 part1 part2 part3 part4 =>
      SFlowMapEntry.explicitEmptyKeyValue _ _ _ _ _ _ _ _ part0 part1 part2 part3 (TFlowNode.to_surface part4)
    | .explicitEmptyKeyEmpty _ _ _ _ _ _ part0 part1 part2 =>
      SFlowMapEntry.explicitEmptyKeyEmpty _ _ _ _ _ _ part0 part1 part2
  termination_by structural derivation

end

end L4YAML.Proofs.Serialization.TraceOf
end
