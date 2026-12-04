import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
import L4YAML.Proofs.Production.FlowKeyLift
import L4YAML.Proofs.Scanner.ColFloor

open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.FlowKeyLift
open L4YAML.Scanner
namespace FlowKeyContextResearch

-- The existing production guard, not a new assumption.
lemma accepted_key_line {s : ScannerState} (h : scanValueValidate s = .ok ())
    (hn : s.inFlow = false) (hp : s.simpleKey.possible = true) :
    s.simpleKey.pos.line = s.line :=
  L4YAML.Proofs.ColFloor.scanValueValidate_key_line h hn hp

-- Reuse the surface separator conversion without changing either property event.
lemma tpropsToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (hp : KeyPair c tc) (h : TCNsProperties n c s e ev) :
    TCNsProperties 0 tc s e ev ∨ SepResidue s e := by
  cases h with
  | tagFirst _ _ _ _ _ ht ho =>
    cases ho with
    | none => exact Or.inl (.tagFirst _ _ _ _ _ ht (.none _))
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsAnchorProperty _ _ _› with
      | mk _ _ _ _ _ hs ha =>
        rcases sep_toKey hp hs.1 with hh | hr
        · exact Or.inl (.tagFirst _ _ _ _ _ ht (.some _ _ _ (.mk _ _ _ _ _ ⟨hh, hs.2⟩ ha)))
        · exact Or.inr (sepResidue_widen (scNsTagProperty_suffix ht.1) (scNsAnchorProperty_suffix ha.1) hr)
  | anchorFirst _ _ _ _ _ ha ho =>
    cases ho with
    | none => exact Or.inl (.anchorFirst _ _ _ _ _ ha (.none _))
    | some =>
      cases ‹TSeq (Lift (SSeparate n c)) TCNsTagProperty _ _ _› with
      | mk _ _ _ _ _ hs ht =>
        rcases sep_toKey hp hs.1 with hh | hr
        · exact Or.inl (.anchorFirst _ _ _ _ _ ha (.some _ _ _ (.mk _ _ _ _ _ ⟨hh, hs.2⟩ ht)))
        · exact Or.inr (sepResidue_widen (scNsAnchorProperty_suffix ha.1) (scNsTagProperty_suffix ht.1) hr)

mutual

lemma tFlowNodeToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (h : TFlowNode n c s e ev) (hp : KeyPair c tc) :
    TFlowNode 0 tc s e ev ∨ SepResidue s e := by
  match h with
  | .alias _ _ _ _ _ h0 =>
    have q0 := scNsAliasNode_suffix h0.1
    exact Or.inl (TFlowNode.alias 0 tc _ _ _ h0)
  | .content _ _ _ _ _ h0 =>
    have q0 := tFlowContent_suffix h0
    rcases tFlowContentToKey h0 hp with h0k | hr
    · exact Or.inl (TFlowNode.content 0 tc _ _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (hr))
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := tprops_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tFlowContent_suffix h2
    rcases tpropsToKey hp h0 with h0k | hr
    · rcases sep_toKey hp h1 with h1k | hr
      · rcases tFlowContentToKey h2 hp with h2k | hr
        · exact Or.inl (TFlowNode.propsContent 0 tc _ _ _ _ _ _ h0k h1k h2k)
        · exact Or.inr (sepResidue_widen (q1.trans q0) (List.suffix_refl _) (hr))
      · exact Or.inr (sepResidue_widen q0 q2 (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q2.trans q1) (hr))
  | .propsEmpty _ _ _ _ _ h0 =>
    have q0 := tprops_suffix h0
    rcases tpropsToKey hp h0 with h0k | hr
    · exact Or.inl (TFlowNode.propsEmpty 0 tc _ _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (hr))
termination_by structural h

lemma tFlowContentToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (h : TFlowContent n c s e ev) (hp : KeyPair c tc) :
    TFlowContent 0 tc s e ev ∨ SepResidue s e := by
  match h with
  | .plain _ _ _ _ h0 =>
    have q0 := snsPlain_suffix h0
    rcases plain_toKey hp h0 with h0k | hr
    · exact Or.inl (TFlowContent.plain 0 tc _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (Or.inl (plainResidue_break hr)))
  | .flowSeq _ _ _ _ _ h0 =>
    have q0 := tFlowSequence_suffix h0
    rcases tFlowSequenceToKey h0 hp with h0k | hr
    · exact Or.inl (TFlowContent.flowSeq 0 tc _ _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (hr))
  | .flowMap _ _ _ _ _ h0 =>
    have q0 := tFlowMapping_suffix h0
    rcases tFlowMappingToKey h0 hp with h0k | hr
    · exact Or.inl (TFlowContent.flowMap 0 tc _ _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (hr))
  | .singleQ _ _ _ _ h0 =>
    have q0 := scSingleQuoted_suffix h0
    rcases singleQuoted_toKey hp h0 with h0k | hr
    · exact Or.inl (TFlowContent.singleQ 0 tc _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (Or.inl (singleResidue_break hr)))
  | .doubleQ _ _ _ _ h0 =>
    have q0 := scDoubleQuoted_suffix h0
    rcases doubleQuoted_toKey hp h0 with h0k | hr
    · exact Or.inl (TFlowContent.doubleQ 0 tc _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (Or.inl (doubleResidue_break hr)))
termination_by structural h

lemma tCFlowJsonContentToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (h : TCFlowJsonContent n c s e ev) (hp : KeyPair c tc) :
    TCFlowJsonContent 0 tc s e ev ∨ SepResidue s e := by
  match h with
  | .flowSeq _ _ _ _ _ h0 =>
    have q0 := tFlowSequence_suffix h0
    rcases tFlowSequenceToKey h0 hp with h0k | hr
    · exact Or.inl (TCFlowJsonContent.flowSeq 0 tc _ _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (hr))
  | .flowMap _ _ _ _ _ h0 =>
    have q0 := tFlowMapping_suffix h0
    rcases tFlowMappingToKey h0 hp with h0k | hr
    · exact Or.inl (TCFlowJsonContent.flowMap 0 tc _ _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (hr))
  | .singleQ _ _ _ _ h0 =>
    have q0 := scSingleQuoted_suffix h0
    rcases singleQuoted_toKey hp h0 with h0k | hr
    · exact Or.inl (TCFlowJsonContent.singleQ 0 tc _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (Or.inl (singleResidue_break hr)))
  | .doubleQ _ _ _ _ h0 =>
    have q0 := scDoubleQuoted_suffix h0
    rcases doubleQuoted_toKey hp h0 with h0k | hr
    · exact Or.inl (TCFlowJsonContent.doubleQ 0 tc _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (Or.inl (doubleResidue_break hr)))
termination_by structural h

lemma tCFlowJsonNodeToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (h : TCFlowJsonNode n c s e ev) (hp : KeyPair c tc) :
    TCFlowJsonNode 0 tc s e ev ∨ SepResidue s e := by
  match h with
  | .content _ _ _ _ _ h0 =>
    have q0 := tCFlowJsonContent_suffix h0
    rcases tCFlowJsonContentToKey h0 hp with h0k | hr
    · exact Or.inl (TCFlowJsonNode.content 0 tc _ _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (hr))
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := tprops_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tCFlowJsonContent_suffix h2
    rcases tpropsToKey hp h0 with h0k | hr
    · rcases sep_toKey hp h1 with h1k | hr
      · rcases tCFlowJsonContentToKey h2 hp with h2k | hr
        · exact Or.inl (TCFlowJsonNode.propsContent 0 tc _ _ _ _ _ _ h0k h1k h2k)
        · exact Or.inr (sepResidue_widen (q1.trans q0) (List.suffix_refl _) (hr))
      · exact Or.inr (sepResidue_widen q0 q2 (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q2.trans q1) (hr))
termination_by structural h

lemma tFlowSequenceToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (h : TFlowSequence n c s e ev) (hp : KeyPair c tc) :
    TFlowSequence 0 tc s e ev ∨ SepResidue s e := by
  match h with
  | .empty _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := glit_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    rcases sepOpt_toKey hp h1 with h1k | hr
    · exact Or.inl (TFlowSequence.empty 0 tc _ _ _ _ h0 h1k h2)
    · exact Or.inr (sepResidue_widen q0 q2 (hr))
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    have q0 := glit_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := tFlowSeqEntries_suffix h2
    have q3 := glit_suffix h3
    rcases sepOpt_toKey hp h1 with h1k | hr
    · rcases tFlowSeqEntriesToKey h2 hp.inFlow with h2k | hr
      · exact Or.inl (TFlowSequence.nonempty 0 tc _ _ _ _ _ _ h0 h1k h2k h3)
      · exact Or.inr (sepResidue_widen (q1.trans q0) q3 (hr))
    · exact Or.inr (sepResidue_widen q0 (q3.trans q2) (hr))
termination_by structural h

lemma tFlowSeqEntriesToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (h : TFlowSeqEntries n c s e ev) (hp : KeyPair c tc) :
    TFlowSeqEntries 0 tc s e ev ∨ SepResidue s e := by
  match h with
  | .single _ _ _ _ _ _ h0 h1 =>
    have q0 := tFlowSeqEntry_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    rcases tFlowSeqEntryToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · exact Or.inl (TFlowSeqEntries.single 0 tc _ _ _ _ h0k h1k)
      · exact Or.inr (sepResidue_widen q0 (List.suffix_refl _) (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) q1 (hr))
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    have q0 := tFlowSeqEntry_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    have q4 := tFlowSeqEntries_suffix h4
    rcases tFlowSeqEntryToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · rcases tFlowSeqEntriesToKey h4 hp with h4k | hr
          · exact Or.inl (TFlowSeqEntries.consMore 0 tc _ _ _ _ _ _ _ _ h0k h1k h2 h3k h4k)
          · exact Or.inr (sepResidue_widen (q3.trans (q2.trans (q1.trans q0))) (List.suffix_refl _) (hr))
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) q4 (hr))
      · exact Or.inr (sepResidue_widen q0 (q4.trans (q3.trans q2)) (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q4.trans (q3.trans (q2.trans q1))) (hr))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    have q0 := tFlowSeqEntry_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    rcases tFlowSeqEntryToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · exact Or.inl (TFlowSeqEntries.consEnd 0 tc _ _ _ _ _ _ h0k h1k h2 h3k)
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) (List.suffix_refl _) (hr))
      · exact Or.inr (sepResidue_widen q0 (q3.trans q2) (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q3.trans (q2.trans q1)) (hr))
termination_by structural h

lemma tFlowSeqEntryToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (h : TFlowSeqEntry n c s e ev) (hp : KeyPair c tc) :
    TFlowSeqEntry 0 tc s e ev ∨ SepResidue s e := by
  match h with
  | .node _ _ _ _ _ h0 =>
    have q0 := tFlowNode_suffix h0
    rcases tFlowNodeToKey h0 hp with h0k | hr
    · exact Or.inl (TFlowSeqEntry.node 0 tc _ _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (hr))
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    have q0 := tFlowNode_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    have q3 := sSeparate_suffix h3
    have q4 := tFlowNode_suffix h4
    rcases tFlowNodeToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · rcases sep_toKey hp h3 with h3k | hr
        · rcases tFlowNodeToKey h4 hp with h4k | hr
          · exact Or.inl (TFlowSeqEntry.pairValue 0 tc _ _ _ _ _ _ _ _ h0k h1k h2 h3k h4k)
          · exact Or.inr (sepResidue_widen (q3.trans (q2.trans (q1.trans q0))) (List.suffix_refl _) (hr))
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) q4 (hr))
      · exact Or.inr (sepResidue_widen q0 (q4.trans (q3.trans q2)) (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q4.trans (q3.trans (q2.trans q1))) (hr))
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := tFlowNode_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    rcases tFlowNodeToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · exact Or.inl (TFlowSeqEntry.pairEmpty 0 tc _ _ _ _ _ h0k h1k h2)
      · exact Or.inr (sepResidue_widen q0 q2 (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q2.trans q1) (hr))
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    have q0 := tCFlowJsonNode_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    have q4 := tFlowNode_suffix h4
    rcases tCFlowJsonNodeToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · rcases tFlowNodeToKey h4 hp with h4k | hr
          · exact Or.inl (TFlowSeqEntry.pairJsonAdjacentValue 0 tc _ _ _ _ _ _ _ _ h0k h1k h2 h3k h4k)
          · exact Or.inr (sepResidue_widen (q3.trans (q2.trans (q1.trans q0))) (List.suffix_refl _) (hr))
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) q4 (hr))
      · exact Or.inr (sepResidue_widen q0 (q4.trans (q3.trans q2)) (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q4.trans (q3.trans (q2.trans q1))) (hr))
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tCFlowJsonNode_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    have q4 := glit_suffix h4
    have q5 := gopt_suffix (fun _ _ => sSeparate_suffix) h5
    have q6 := tFlowNode_suffix h6
    rcases sep_toKey hp h1 with h1k | hr
    · rcases tCFlowJsonNodeToKey h2 hp with h2k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · rcases sepOpt_toKey hp h5 with h5k | hr
          · rcases tFlowNodeToKey h6 hp with h6k | hr
            · exact Or.inl (TFlowSeqEntry.explicitPairJsonAdjacentValue 0 tc _ _ _ _ _ _ _ _ _ _ h0 h1k h2k h3k h4 h5k h6k)
            · exact Or.inr (sepResidue_widen (q5.trans (q4.trans (q3.trans (q2.trans (q1.trans q0))))) (List.suffix_refl _) (hr))
          · exact Or.inr (sepResidue_widen (q4.trans (q3.trans (q2.trans (q1.trans q0)))) q6 (hr))
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) (q6.trans (q5.trans q4)) (hr))
      · exact Or.inr (sepResidue_widen (q1.trans q0) (q6.trans (q5.trans (q4.trans q3))) (hr))
    · exact Or.inr (sepResidue_widen q0 (q6.trans (q5.trans (q4.trans (q3.trans q2)))) (hr))
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tFlowNode_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    have q4 := glit_suffix h4
    have q5 := sSeparate_suffix h5
    have q6 := tFlowNode_suffix h6
    rcases sep_toKey hp h1 with h1k | hr
    · rcases tFlowNodeToKey h2 hp with h2k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · rcases sep_toKey hp h5 with h5k | hr
          · rcases tFlowNodeToKey h6 hp with h6k | hr
            · exact Or.inl (TFlowSeqEntry.explicitPairValue 0 tc _ _ _ _ _ _ _ _ _ _ h0 h1k h2k h3k h4 h5k h6k)
            · exact Or.inr (sepResidue_widen (q5.trans (q4.trans (q3.trans (q2.trans (q1.trans q0))))) (List.suffix_refl _) (hr))
          · exact Or.inr (sepResidue_widen (q4.trans (q3.trans (q2.trans (q1.trans q0)))) q6 (hr))
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) (q6.trans (q5.trans q4)) (hr))
      · exact Or.inr (sepResidue_widen (q1.trans q0) (q6.trans (q5.trans (q4.trans q3))) (hr))
    · exact Or.inr (sepResidue_widen q0 (q6.trans (q5.trans (q4.trans (q3.trans q2)))) (hr))
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tFlowNode_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    have q4 := glit_suffix h4
    rcases sep_toKey hp h1 with h1k | hr
    · rcases tFlowNodeToKey h2 hp with h2k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · exact Or.inl (TFlowSeqEntry.explicitPairEmpty 0 tc _ _ _ _ _ _ _ h0 h1k h2k h3k h4)
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) q4 (hr))
      · exact Or.inr (sepResidue_widen (q1.trans q0) (q4.trans q3) (hr))
    · exact Or.inr (sepResidue_widen q0 (q4.trans (q3.trans q2)) (hr))
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tFlowNode_suffix h2
    rcases sep_toKey hp h1 with h1k | hr
    · rcases tFlowNodeToKey h2 hp with h2k | hr
      · exact Or.inl (TFlowSeqEntry.explicitPairKeyOnly 0 tc _ _ _ _ _ h0 h1k h2k)
      · exact Or.inr (sepResidue_widen (q1.trans q0) (List.suffix_refl _) (hr))
    · exact Or.inr (sepResidue_widen q0 q2 (hr))
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    rcases sep_toKey hp h1 with h1k | hr
    · exact Or.inl (TFlowSeqEntry.explicitPairEmptyNodes 0 tc _ _ _ h0 h1k)
    · exact Or.inr (sepResidue_widen q0 (List.suffix_refl _) (hr))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tFlowNode_suffix h2
    rcases sep_toKey hp h1 with h1k | hr
    · rcases tFlowNodeToKey h2 hp with h2k | hr
      · exact Or.inl (TFlowSeqEntry.emptyKeyValue 0 tc _ _ _ _ _ h0 h1k h2k)
      · exact Or.inr (sepResidue_widen (q1.trans q0) (List.suffix_refl _) (hr))
    · exact Or.inr (sepResidue_widen q0 q2 (hr))
  | .emptyKeyEmpty _ _ _ _ h0 =>
    have q0 := glit_suffix h0
    exact Or.inl (TFlowSeqEntry.emptyKeyEmpty 0 tc _ _ h0)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := glit_suffix h2
    have q3 := sSeparate_suffix h3
    have q4 := tFlowNode_suffix h4
    rcases sep_toKey hp h1 with h1k | hr
    · rcases sep_toKey hp h3 with h3k | hr
      · rcases tFlowNodeToKey h4 hp with h4k | hr
        · exact Or.inl (TFlowSeqEntry.explicitEmptyKeyValue 0 tc _ _ _ _ _ _ _ h0 h1k h2 h3k h4k)
        · exact Or.inr (sepResidue_widen (q3.trans (q2.trans (q1.trans q0))) (List.suffix_refl _) (hr))
      · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) q4 (hr))
    · exact Or.inr (sepResidue_widen q0 (q4.trans (q3.trans q2)) (hr))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := glit_suffix h2
    rcases sep_toKey hp h1 with h1k | hr
    · exact Or.inl (TFlowSeqEntry.explicitEmptyKeyEmpty 0 tc _ _ _ _ h0 h1k h2)
    · exact Or.inr (sepResidue_widen q0 q2 (hr))
termination_by structural h

lemma tFlowMappingToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (h : TFlowMapping n c s e ev) (hp : KeyPair c tc) :
    TFlowMapping 0 tc s e ev ∨ SepResidue s e := by
  match h with
  | .empty _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := glit_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    rcases sepOpt_toKey hp h1 with h1k | hr
    · exact Or.inl (TFlowMapping.empty 0 tc _ _ _ _ h0 h1k h2)
    · exact Or.inr (sepResidue_widen q0 q2 (hr))
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    have q0 := glit_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := tFlowMapEntries_suffix h2
    have q3 := glit_suffix h3
    rcases sepOpt_toKey hp h1 with h1k | hr
    · rcases tFlowMapEntriesToKey h2 hp.inFlow with h2k | hr
      · exact Or.inl (TFlowMapping.nonempty 0 tc _ _ _ _ _ _ h0 h1k h2k h3)
      · exact Or.inr (sepResidue_widen (q1.trans q0) q3 (hr))
    · exact Or.inr (sepResidue_widen q0 (q3.trans q2) (hr))
termination_by structural h

lemma tFlowMapEntriesToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (h : TFlowMapEntries n c s e ev) (hp : KeyPair c tc) :
    TFlowMapEntries 0 tc s e ev ∨ SepResidue s e := by
  match h with
  | .single _ _ _ _ _ _ h0 h1 =>
    have q0 := tFlowMapEntry_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    rcases tFlowMapEntryToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · exact Or.inl (TFlowMapEntries.single 0 tc _ _ _ _ h0k h1k)
      · exact Or.inr (sepResidue_widen q0 (List.suffix_refl _) (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) q1 (hr))
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    have q0 := tFlowMapEntry_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    have q4 := tFlowMapEntries_suffix h4
    rcases tFlowMapEntryToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · rcases tFlowMapEntriesToKey h4 hp with h4k | hr
          · exact Or.inl (TFlowMapEntries.consMore 0 tc _ _ _ _ _ _ _ _ h0k h1k h2 h3k h4k)
          · exact Or.inr (sepResidue_widen (q3.trans (q2.trans (q1.trans q0))) (List.suffix_refl _) (hr))
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) q4 (hr))
      · exact Or.inr (sepResidue_widen q0 (q4.trans (q3.trans q2)) (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q4.trans (q3.trans (q2.trans q1))) (hr))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3 =>
    have q0 := tFlowMapEntry_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    rcases tFlowMapEntryToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · exact Or.inl (TFlowMapEntries.consEnd 0 tc _ _ _ _ _ _ h0k h1k h2 h3k)
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) (List.suffix_refl _) (hr))
      · exact Or.inr (sepResidue_widen q0 (q3.trans q2) (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q3.trans (q2.trans q1)) (hr))
termination_by structural h

lemma tFlowMapEntryToKey {n : Nat} {c tc : YamlContext} {s e : SurfPos} {ev : List Event}
    (h : TFlowMapEntry n c s e ev) (hp : KeyPair c tc) :
    TFlowMapEntry 0 tc s e ev ∨ SepResidue s e := by
  match h with
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tFlowNode_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    have q4 := glit_suffix h4
    have q5 := sSeparate_suffix h5
    have q6 := tFlowNode_suffix h6
    rcases sep_toKey hp h1 with h1k | hr
    · rcases tFlowNodeToKey h2 hp with h2k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · rcases sep_toKey hp h5 with h5k | hr
          · rcases tFlowNodeToKey h6 hp with h6k | hr
            · exact Or.inl (TFlowMapEntry.explicitValue 0 tc _ _ _ _ _ _ _ _ _ _ h0 h1k h2k h3k h4 h5k h6k)
            · exact Or.inr (sepResidue_widen (q5.trans (q4.trans (q3.trans (q2.trans (q1.trans q0))))) (List.suffix_refl _) (hr))
          · exact Or.inr (sepResidue_widen (q4.trans (q3.trans (q2.trans (q1.trans q0)))) q6 (hr))
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) (q6.trans (q5.trans q4)) (hr))
      · exact Or.inr (sepResidue_widen (q1.trans q0) (q6.trans (q5.trans (q4.trans q3))) (hr))
    · exact Or.inr (sepResidue_widen q0 (q6.trans (q5.trans (q4.trans (q3.trans q2)))) (hr))
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tFlowNode_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    have q4 := glit_suffix h4
    rcases sep_toKey hp h1 with h1k | hr
    · rcases tFlowNodeToKey h2 hp with h2k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · exact Or.inl (TFlowMapEntry.explicitEmpty 0 tc _ _ _ _ _ _ _ h0 h1k h2k h3k h4)
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) q4 (hr))
      · exact Or.inr (sepResidue_widen (q1.trans q0) (q4.trans q3) (hr))
    · exact Or.inr (sepResidue_widen q0 (q4.trans (q3.trans q2)) (hr))
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tFlowNode_suffix h2
    rcases sep_toKey hp h1 with h1k | hr
    · rcases tFlowNodeToKey h2 hp with h2k | hr
      · exact Or.inl (TFlowMapEntry.explicitKeyOnly 0 tc _ _ _ _ _ h0 h1k h2k)
      · exact Or.inr (sepResidue_widen (q1.trans q0) (List.suffix_refl _) (hr))
    · exact Or.inr (sepResidue_widen q0 q2 (hr))
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    have q0 := tFlowNode_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    have q3 := sSeparate_suffix h3
    have q4 := tFlowNode_suffix h4
    rcases tFlowNodeToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · rcases sep_toKey hp h3 with h3k | hr
        · rcases tFlowNodeToKey h4 hp with h4k | hr
          · exact Or.inl (TFlowMapEntry.implicitValue 0 tc _ _ _ _ _ _ _ _ h0k h1k h2 h3k h4k)
          · exact Or.inr (sepResidue_widen (q3.trans (q2.trans (q1.trans q0))) (List.suffix_refl _) (hr))
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) q4 (hr))
      · exact Or.inr (sepResidue_widen q0 (q4.trans (q3.trans q2)) (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q4.trans (q3.trans (q2.trans q1))) (hr))
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := tFlowNode_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    rcases tFlowNodeToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · exact Or.inl (TFlowMapEntry.implicitEmpty 0 tc _ _ _ _ _ h0k h1k h2)
      · exact Or.inr (sepResidue_widen q0 q2 (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q2.trans q1) (hr))
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    have q0 := tCFlowJsonNode_suffix h0
    have q1 := gopt_suffix (fun _ _ => sSeparate_suffix) h1
    have q2 := glit_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    have q4 := tFlowNode_suffix h4
    rcases tCFlowJsonNodeToKey h0 hp with h0k | hr
    · rcases sepOpt_toKey hp h1 with h1k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · rcases tFlowNodeToKey h4 hp with h4k | hr
          · exact Or.inl (TFlowMapEntry.jsonKeyAdjacentValue 0 tc _ _ _ _ _ _ _ _ h0k h1k h2 h3k h4k)
          · exact Or.inr (sepResidue_widen (q3.trans (q2.trans (q1.trans q0))) (List.suffix_refl _) (hr))
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) q4 (hr))
      · exact Or.inr (sepResidue_widen q0 (q4.trans (q3.trans q2)) (hr))
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (q4.trans (q3.trans (q2.trans q1))) (hr))
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tCFlowJsonNode_suffix h2
    have q3 := gopt_suffix (fun _ _ => sSeparate_suffix) h3
    have q4 := glit_suffix h4
    have q5 := gopt_suffix (fun _ _ => sSeparate_suffix) h5
    have q6 := tFlowNode_suffix h6
    rcases sep_toKey hp h1 with h1k | hr
    · rcases tCFlowJsonNodeToKey h2 hp with h2k | hr
      · rcases sepOpt_toKey hp h3 with h3k | hr
        · rcases sepOpt_toKey hp h5 with h5k | hr
          · rcases tFlowNodeToKey h6 hp with h6k | hr
            · exact Or.inl (TFlowMapEntry.explicitJsonKeyAdjacentValue 0 tc _ _ _ _ _ _ _ _ _ _ h0 h1k h2k h3k h4 h5k h6k)
            · exact Or.inr (sepResidue_widen (q5.trans (q4.trans (q3.trans (q2.trans (q1.trans q0))))) (List.suffix_refl _) (hr))
          · exact Or.inr (sepResidue_widen (q4.trans (q3.trans (q2.trans (q1.trans q0)))) q6 (hr))
        · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) (q6.trans (q5.trans q4)) (hr))
      · exact Or.inr (sepResidue_widen (q1.trans q0) (q6.trans (q5.trans (q4.trans q3))) (hr))
    · exact Or.inr (sepResidue_widen q0 (q6.trans (q5.trans (q4.trans (q3.trans q2)))) (hr))
  | .bareKey _ _ _ _ _ h0 =>
    have q0 := tFlowNode_suffix h0
    rcases tFlowNodeToKey h0 hp with h0k | hr
    · exact Or.inl (TFlowMapEntry.bareKey 0 tc _ _ _ h0k)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (List.suffix_refl _) (hr))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := tFlowNode_suffix h2
    rcases sep_toKey hp h1 with h1k | hr
    · rcases tFlowNodeToKey h2 hp with h2k | hr
      · exact Or.inl (TFlowMapEntry.emptyKeyValue 0 tc _ _ _ _ _ h0 h1k h2k)
      · exact Or.inr (sepResidue_widen (q1.trans q0) (List.suffix_refl _) (hr))
    · exact Or.inr (sepResidue_widen q0 q2 (hr))
  | .emptyKeyEmpty _ _ _ _ h0 =>
    have q0 := glit_suffix h0
    exact Or.inl (TFlowMapEntry.emptyKeyEmpty 0 tc _ _ h0)
  | .explicitEmptyNodes _ _ _ _ _ h0 h1 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    rcases sep_toKey hp h1 with h1k | hr
    · exact Or.inl (TFlowMapEntry.explicitEmptyNodes 0 tc _ _ _ h0 h1k)
    · exact Or.inr (sepResidue_widen q0 (List.suffix_refl _) (hr))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := glit_suffix h2
    have q3 := sSeparate_suffix h3
    have q4 := tFlowNode_suffix h4
    rcases sep_toKey hp h1 with h1k | hr
    · rcases sep_toKey hp h3 with h3k | hr
      · rcases tFlowNodeToKey h4 hp with h4k | hr
        · exact Or.inl (TFlowMapEntry.explicitEmptyKeyValue 0 tc _ _ _ _ _ _ _ h0 h1k h2 h3k h4k)
        · exact Or.inr (sepResidue_widen (q3.trans (q2.trans (q1.trans q0))) (List.suffix_refl _) (hr))
      · exact Or.inr (sepResidue_widen (q2.trans (q1.trans q0)) q4 (hr))
    · exact Or.inr (sepResidue_widen q0 (q4.trans (q3.trans q2)) (hr))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2 =>
    have q0 := glit_suffix h0
    have q1 := sSeparate_suffix h1
    have q2 := glit_suffix h2
    rcases sep_toKey hp h1 with h1k | hr
    · exact Or.inl (TFlowMapEntry.explicitEmptyKeyEmpty 0 tc _ _ _ _ h0 h1k h2)
    · exact Or.inr (sepResidue_widen q0 q2 (hr))
termination_by structural h

end

lemma implicitKey_of_noResidue {n : Nat} {s e colon : SurfPos} {ev : List Event}
    (h : TFlowNode n .flowOut s e ev) (hn : ¬ SepResidue s e)
    (sep : GOpt SSeparateInLine e colon) : TImplicitKey s colon ev :=
  .jsonKey _ _ _ _ ((tFlowNodeToKey h (Or.inl ⟨rfl, rfl⟩)).resolve_right hn) sep

#print axioms accepted_key_line
#print axioms tFlowNodeToKey
#print axioms implicitKey_of_noResidue
end FlowKeyContextResearch
