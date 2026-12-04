/- Research-only annotated counterpart of existing FlowKeyLift.
   Structural arms are generated from the exact upstream source, with the
   event indices retained. No production module is changed. -/
module
public import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
public import L4YAML.Proofs.Production.FlowKeyLift
public meta import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow
public meta import L4YAML.Proofs.Production.FlowKeyLift
public section

namespace FlowTraceKeyResearch
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.FlowKeyLift L4YAML.Proofs.SurfaceSpan

lemma trace_props_toKey {n : Nat} {c tc : YamlContext} (hp : KeyPair c tc)
    {s s' : SurfPos} {ev : List Event} (h : TCNsProperties n c s s' ev) :
    TCNsProperties 0 tc s s' ev ∨ SepResidue s s' := by
  cases h with
  | tagFirst _ _ _ _ _ ht ho =>
    cases ho with
    | none => exact Or.inl (TCNsProperties.tagFirst _ _ _ _ _ ht (TOpt.none _))
    | some _ _ _ hs =>
      cases hs with
      | mk _ _ _ _ _ hsep ha =>
        rcases sep_toKey hp hsep.1 with hs' | hr
        · exact Or.inl (TCNsProperties.tagFirst _ _ _ _ _ ht
            (TOpt.some _ _ _ (TSeq.mk _ _ _ _ _ ⟨hs', hsep.2⟩ ha)))
        · exact Or.inr (breakOrEnd_extend_right (scNsAnchorProperty_suffix ha.1)
            (breakOrEnd_extend_left (scNsTagProperty_suffix ht.1) hr))
  | anchorFirst _ _ _ _ _ ha ho =>
    cases ho with
    | none => exact Or.inl (TCNsProperties.anchorFirst _ _ _ _ _ ha (TOpt.none _))
    | some _ _ _ hs =>
      cases hs with
      | mk _ _ _ _ _ hsep ht =>
        rcases sep_toKey hp hsep.1 with hs' | hr
        · exact Or.inl (TCNsProperties.anchorFirst _ _ _ _ _ ha
            (TOpt.some _ _ _ (TSeq.mk _ _ _ _ _ ⟨hs', hsep.2⟩ ht)))
        · exact Or.inr (breakOrEnd_extend_right (scNsTagProperty_suffix ht.1)
            (breakOrEnd_extend_left (scNsAnchorProperty_suffix ha.1) hr))

mutual

/-- **The conversion**: a flow node re-reads at index 0 in the paired
    key context, unless some interior crossed a line. -/
lemma trace_flowNode_toKey {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    {ev : List Event} (h : TFlowNode n c s s' ev) (hp : KeyPair c tc) :
    TFlowNode 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .alias _ _ _ _ _ ha =>
    exact Or.inl (TFlowNode.alias 0 tc _ _ _ ha)
  | .content _ _ _ _ _ hc =>
    rcases trace_flowContent_toKey hc hp with hc2 | hres
    · exact Or.inl (TFlowNode.content 0 tc _ _ _ hc2)
    · exact Or.inr hres
  | .propsContent _ _ _ _ _ _ _ _ hprops hsep hc =>
    have qprops := tprops_suffix hprops
    have qsep := sSeparate_suffix hsep
    have qc := tFlowContent_suffix hc
    rcases trace_props_toKey hp hprops with hprops2 | hres
    · rcases sep_toKey hp hsep with hsep2 | hres
      · rcases trace_flowContent_toKey hc hp with hc2 | hres
        · exact Or.inl (TFlowNode.propsContent 0 tc _ _ _ _ _ _ hprops2 hsep2 hc2)
        · exact Or.inr (sepResidue_widen (qsep.trans qprops) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen qprops qc hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qc.trans qsep) hres)
  | .propsEmpty _ _ _ _ _ hprops =>
    rcases trace_props_toKey hp hprops with hprops2 | hres
    · exact Or.inl (TFlowNode.propsEmpty 0 tc _ _ _ hprops2)
    · exact Or.inr hres
termination_by structural h

/-- `[161] c-flow-json-content` re-reads: the four bracket forms and the
    three scalar styles. -/
lemma trace_flowContent_toKey {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    {ev : List Event} (h : TFlowContent n c s s' ev) (hp : KeyPair c tc) :
    TFlowContent 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .plain _ _ _ _ hpl =>
    rcases plain_toKey hp hpl with hpl2 | hres
    · exact Or.inl (TFlowContent.plain 0 tc _ _ hpl2)
    · exact Or.inr (Or.inl (plainResidue_break hres))
  | .flowSeq _ _ _ _ _ hfs =>
    rcases trace_flowSequence_toKey hfs hp with hfs2 | hres
    · exact Or.inl (TFlowContent.flowSeq 0 tc _ _ _ hfs2)
    · exact Or.inr hres
  | .flowMap _ _ _ _ _ hfm =>
    rcases trace_flowMapping_toKey hfm hp with hfm2 | hres
    · exact Or.inl (TFlowContent.flowMap 0 tc _ _ _ hfm2)
    · exact Or.inr hres
  | .singleQ _ _ _ _ hsq =>
    rcases singleQuoted_toKey hp hsq with hsq2 | hres
    · exact Or.inl (TFlowContent.singleQ 0 tc _ _ hsq2)
    · exact Or.inr (Or.inl (singleResidue_break hres))
  | .doubleQ _ _ _ _ hdq =>
    rcases doubleQuoted_toKey hp hdq with hdq2 | hres
    · exact Or.inl (TFlowContent.doubleQ 0 tc _ _ hdq2)
    · exact Or.inr (Or.inl (doubleResidue_break hres))
termination_by structural h

/-- `[137] c-flow-sequence` re-reads; its entries convert at
    `inFlowCtx tc`, its brackets at `tc`. -/
lemma trace_scFlowJsonContent_toKey {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    {ev : List Event} (h : TCFlowJsonContent n c s s' ev) (hp : KeyPair c tc) :
    TCFlowJsonContent 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .flowSeq _ _ _ _ _ hfs =>
    rcases trace_flowSequence_toKey hfs hp with hfs2 | hres
    · exact Or.inl (TCFlowJsonContent.flowSeq 0 tc _ _ _ hfs2)
    · exact Or.inr hres
  | .flowMap _ _ _ _ _ hfm =>
    rcases trace_flowMapping_toKey hfm hp with hfm2 | hres
    · exact Or.inl (TCFlowJsonContent.flowMap 0 tc _ _ _ hfm2)
    · exact Or.inr hres
  | .singleQ _ _ _ _ hsq =>
    rcases singleQuoted_toKey hp hsq with hsq2 | hres
    · exact Or.inl (TCFlowJsonContent.singleQ 0 tc _ _ hsq2)
    · exact Or.inr (Or.inl (singleResidue_break hres))
  | .doubleQ _ _ _ _ hdq =>
    rcases doubleQuoted_toKey hp hdq with hdq2 | hres
    · exact Or.inl (TCFlowJsonContent.doubleQ 0 tc _ _ hdq2)
    · exact Or.inr (Or.inl (doubleResidue_break hres))
termination_by structural h

lemma trace_scFlowJsonNode_toKey {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    {ev : List Event} (h : TCFlowJsonNode n c s s' ev) (hp : KeyPair c tc) :
    TCFlowJsonNode 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .content _ _ _ _ _ hc =>
    rcases trace_scFlowJsonContent_toKey hc hp with hc2 | hres
    · exact Or.inl (TCFlowJsonNode.content 0 tc _ _ _ hc2)
    · exact Or.inr hres
  | .propsContent _ _ _ _ _ _ _ _ hprops hsep hc =>
    have qprops := tprops_suffix hprops
    have qsep := sSeparate_suffix hsep
    have qc := tCFlowJsonContent_suffix hc
    rcases trace_props_toKey hp hprops with hprops2 | hres
    · rcases sep_toKey hp hsep with hsep2 | hres
      · rcases trace_scFlowJsonContent_toKey hc hp with hc2 | hres
        · exact Or.inl (TCFlowJsonNode.propsContent 0 tc _ _ _ _ _ _ hprops2 hsep2 hc2)
        · exact Or.inr (sepResidue_widen (qsep.trans qprops) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen qprops qc hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qc.trans qsep) hres)
termination_by structural h

lemma trace_flowSequence_toKey {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    {ev : List Event} (h : TFlowSequence n c s s' ev) (hp : KeyPair c tc) :
    TFlowSequence 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .empty _ _ _ _ _ _ hl1 hsep hl2 =>
    have ql1 := glit_suffix hl1
    have ql2 := glit_suffix hl2
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowSequence.empty 0 tc _ _ _ _ hl1 hsep2 hl2)
    · exact Or.inr (sepResidue_widen ql1 ql2 hres)
  | .nonempty _ _ _ _ _ _ _ _ hl1 hsep hent hl2 =>
    have ql1 := glit_suffix hl1
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    have qent := tFlowSeqEntries_suffix hent
    have ql2 := glit_suffix hl2
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · rcases trace_flowSeqEntries_toKey hent hp.inFlow with hent2 | hres
      · exact Or.inl (TFlowSequence.nonempty 0 tc _ _ _ _ _ _ hl1 hsep2 hent2 hl2)
      · exact Or.inr (sepResidue_widen (qsep.trans ql1) ql2 hres)
    · exact Or.inr (sepResidue_widen ql1 (ql2.trans qent) hres)
termination_by structural h

/-- `[138] ns-s-flow-seq-entries` re-reads — the comma-separated run. -/
lemma trace_flowSeqEntries_toKey {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    {ev : List Event} (h : TFlowSeqEntries n c s s' ev) (hp : KeyPair c tc) :
    TFlowSeqEntries 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .single _ _ _ _ _ _ hent hsep =>
    have qent := tFlowSeqEntry_suffix hent
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    rcases trace_flowSeqEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep with hsep2 | hres
      · exact Or.inl (TFlowSeqEntries.single 0 tc _ _ _ _ hent2 hsep2)
      · exact Or.inr (sepResidue_widen qent (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) qsep hres)
  | .consMore _ _ _ _ _ _ _ _ _ _ hent hsep1 hcomma hsep2 hrest =>
    have qent := tFlowSeqEntry_suffix hent
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcomma := glit_suffix hcomma
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qrest := tFlowSeqEntries_suffix hrest
    rcases trace_flowSeqEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases trace_flowSeqEntries_toKey hrest hp with hrest2 | hres
          · exact Or.inl (TFlowSeqEntries.consMore 0 tc _ _ _ _ _ _ _ _ hent2 hsep1b hcomma hsep2b hrest2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcomma.trans (qsep1.trans qent))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcomma.trans (qsep1.trans qent)) qrest hres)
      · exact Or.inr (sepResidue_widen qent (qrest.trans (qsep2.trans qcomma)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qrest.trans (qsep2.trans (qcomma.trans qsep1))) hres)
  | .consEnd _ _ _ _ _ _ _ _ hent hsep1 hcomma hsep2 =>
    have qent := tFlowSeqEntry_suffix hent
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcomma := glit_suffix hcomma
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    rcases trace_flowSeqEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · exact Or.inl (TFlowSeqEntries.consEnd 0 tc _ _ _ _ _ _ hent2 hsep1b hcomma hsep2b)
        · exact Or.inr (sepResidue_widen (qcomma.trans (qsep1.trans qent)) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen qent (qsep2.trans qcomma) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qsep2.trans (qcomma.trans qsep1)) hres)
termination_by structural h

/-- `[139] ns-flow-seq-entry` re-reads: a node, or a single pair in
    any of its ten written forms. -/
lemma trace_flowSeqEntry_toKey {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    {ev : List Event} (h : TFlowSeqEntry n c s s' ev) (hp : KeyPair c tc) :
    TFlowSeqEntry 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .node _ _ _ _ _ hn =>
    rcases trace_flowNode_toKey hn hp with hn2 | hres
    · exact Or.inl (TFlowSeqEntry.node 0 tc _ _ _ hn2)
    · exact Or.inr hres
  | .pairValue _ _ _ _ _ _ _ _ _ _ hk hsep1 hcolon hsep2 hv =>
    have qk := tFlowNode_suffix hk
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := sSeparate_suffix hsep2
    have qv := tFlowNode_suffix hv
    rcases trace_flowNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sep_toKey hp hsep2 with hsep2b | hres
        · rcases trace_flowNode_toKey hv hp with hv2 | hres
          · exact Or.inl (TFlowSeqEntry.pairValue 0 tc _ _ _ _ _ _ _ _ hk2 hsep1b hcolon hsep2b hv2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qk))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qk)) qv hres)
      · exact Or.inr (sepResidue_widen qk (qv.trans (qsep2.trans qcolon)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qv.trans (qsep2.trans (qcolon.trans qsep1))) hres)
  | .pairEmpty _ _ _ _ _ _ _ hk hsep hcolon =>
    have qk := tFlowNode_suffix hk
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    have qcolon := glit_suffix hcolon
    rcases trace_flowNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep with hsep2 | hres
      · exact Or.inl (TFlowSeqEntry.pairEmpty 0 tc _ _ _ _ _ hk2 hsep2 hcolon)
      · exact Or.inr (sepResidue_widen qk qcolon hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qcolon.trans qsep) hres)
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ hk hsep1 hcolon hsep2 hv =>
    have qk := tCFlowJsonNode_suffix hk
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qv := tFlowNode_suffix hv
    rcases trace_scFlowJsonNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases trace_flowNode_toKey hv hp with hv2 | hres
          · exact Or.inl (TFlowSeqEntry.pairJsonAdjacentValue 0 tc _ _ _ _ _ _ _ _ hk2 hsep1b hcolon hsep2b hv2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qk))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qk)) qv hres)
      · exact Or.inr (sepResidue_widen qk (qv.trans (qsep2.trans qcolon)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qv.trans (qsep2.trans (qcolon.trans qsep1))) hres)
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon hsep3 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tCFlowJsonNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    have qsep3 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep3
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases trace_scFlowJsonNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases sepOpt_toKey hp hsep3 with hsep3b | hres
          · rcases trace_flowNode_toKey hv hp with hv2 | hres
            · exact Or.inl (TFlowSeqEntry.explicitPairJsonAdjacentValue 0 tc _ _ _ _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon hsep3b hv2)
            · exact Or.inr (sepResidue_widen (qsep3.trans (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq))))) (List.suffix_refl _) hres)
          · exact Or.inr (sepResidue_widen (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq)))) qv hres)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) (qv.trans (qsep3.trans qcolon)) hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qv.trans (qsep3.trans (qcolon.trans qsep2))) hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep3.trans (qcolon.trans (qsep2.trans qk)))) hres)
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon hsep3 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tFlowNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    have qsep3 := sSeparate_suffix hsep3
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases trace_flowNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases sep_toKey hp hsep3 with hsep3b | hres
          · rcases trace_flowNode_toKey hv hp with hv2 | hres
            · exact Or.inl (TFlowSeqEntry.explicitPairValue 0 tc _ _ _ _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon hsep3b hv2)
            · exact Or.inr (sepResidue_widen (qsep3.trans (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq))))) (List.suffix_refl _) hres)
          · exact Or.inr (sepResidue_widen (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq)))) qv hres)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) (qv.trans (qsep3.trans qcolon)) hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qv.trans (qsep3.trans (qcolon.trans qsep2))) hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep3.trans (qcolon.trans (qsep2.trans qk)))) hres)
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tFlowNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases trace_flowNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · exact Or.inl (TFlowSeqEntry.explicitPairEmpty 0 tc _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) qcolon hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qcolon.trans qsep2) hres)
    · exact Or.inr (sepResidue_widen qq (qcolon.trans (qsep2.trans qk)) hres)
  | .explicitPairKeyOnly _ _ _ _ _ _ _ hq hsep hk =>
    have qq := glit_suffix hq
    have qsep := sSeparate_suffix hsep
    have qk := tFlowNode_suffix hk
    rcases sep_toKey hp hsep with hsep2 | hres
    · rcases trace_flowNode_toKey hk hp with hk2 | hres
      · exact Or.inl (TFlowSeqEntry.explicitPairKeyOnly 0 tc _ _ _ _ _ hq hsep2 hk2)
      · exact Or.inr (sepResidue_widen (qsep.trans qq) (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen qq qk hres)
  | .explicitPairEmptyNodes _ _ _ _ _ hq hsep =>
    have qq := glit_suffix hq
    rcases sep_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowSeqEntry.explicitPairEmptyNodes 0 tc _ _ _ hq hsep2)
    · exact Or.inr (sepResidue_widen qq (List.suffix_refl _) hres)
  | .emptyKeyValue _ _ _ _ _ _ _ hcolon hsep hv =>
    have qcolon := glit_suffix hcolon
    have qsep := sSeparate_suffix hsep
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep with hsep2 | hres
    · rcases trace_flowNode_toKey hv hp with hv2 | hres
      · exact Or.inl (TFlowSeqEntry.emptyKeyValue 0 tc _ _ _ _ _ hcolon hsep2 hv2)
      · exact Or.inr (sepResidue_widen (qsep.trans qcolon) (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen qcolon qv hres)
  | .emptyKeyEmpty _ _ _ _ hcolon =>
    exact Or.inl (TFlowSeqEntry.emptyKeyEmpty 0 tc _ _ hcolon)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ hq hsep1 hcolon hsep2 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := sSeparate_suffix hsep2
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases sep_toKey hp hsep2 with hsep2b | hres
      · rcases trace_flowNode_toKey hv hp with hv2 | hres
        · exact Or.inl (TFlowSeqEntry.explicitEmptyKeyValue 0 tc _ _ _ _ _ _ _ hq hsep1b hcolon hsep2b hv2)
        · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qq))) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qq)) qv hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep2.trans qcolon)) hres)
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ hq hsep hcolon =>
    have qq := glit_suffix hq
    have qcolon := glit_suffix hcolon
    rcases sep_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowSeqEntry.explicitEmptyKeyEmpty 0 tc _ _ _ _ hq hsep2 hcolon)
    · exact Or.inr (sepResidue_widen qq qcolon hres)
termination_by structural h

/-- `[140] c-flow-mapping` re-reads; the same split as the sequence. -/
lemma trace_flowMapping_toKey {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    {ev : List Event} (h : TFlowMapping n c s s' ev) (hp : KeyPair c tc) :
    TFlowMapping 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .empty _ _ _ _ _ _ hl1 hsep hl2 =>
    have ql1 := glit_suffix hl1
    have ql2 := glit_suffix hl2
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowMapping.empty 0 tc _ _ _ _ hl1 hsep2 hl2)
    · exact Or.inr (sepResidue_widen ql1 ql2 hres)
  | .nonempty _ _ _ _ _ _ _ _ hl1 hsep hent hl2 =>
    have ql1 := glit_suffix hl1
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    have qent := tFlowMapEntries_suffix hent
    have ql2 := glit_suffix hl2
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · rcases trace_flowMapEntries_toKey hent hp.inFlow with hent2 | hres
      · exact Or.inl (TFlowMapping.nonempty 0 tc _ _ _ _ _ _ hl1 hsep2 hent2 hl2)
      · exact Or.inr (sepResidue_widen (qsep.trans ql1) ql2 hres)
    · exact Or.inr (sepResidue_widen ql1 (ql2.trans qent) hres)
termination_by structural h

/-- `[141] ns-s-flow-map-entries` re-reads — the comma-separated run. -/
lemma trace_flowMapEntries_toKey {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    {ev : List Event} (h : TFlowMapEntries n c s s' ev) (hp : KeyPair c tc) :
    TFlowMapEntries 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .single _ _ _ _ _ _ hent hsep =>
    have qent := tFlowMapEntry_suffix hent
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    rcases trace_flowMapEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep with hsep2 | hres
      · exact Or.inl (TFlowMapEntries.single 0 tc _ _ _ _ hent2 hsep2)
      · exact Or.inr (sepResidue_widen qent (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) qsep hres)
  | .consMore _ _ _ _ _ _ _ _ _ _ hent hsep1 hcomma hsep2 hrest =>
    have qent := tFlowMapEntry_suffix hent
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcomma := glit_suffix hcomma
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qrest := tFlowMapEntries_suffix hrest
    rcases trace_flowMapEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases trace_flowMapEntries_toKey hrest hp with hrest2 | hres
          · exact Or.inl (TFlowMapEntries.consMore 0 tc _ _ _ _ _ _ _ _ hent2 hsep1b hcomma hsep2b hrest2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcomma.trans (qsep1.trans qent))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcomma.trans (qsep1.trans qent)) qrest hres)
      · exact Or.inr (sepResidue_widen qent (qrest.trans (qsep2.trans qcomma)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qrest.trans (qsep2.trans (qcomma.trans qsep1))) hres)
  | .consEnd _ _ _ _ _ _ _ _ hent hsep1 hcomma hsep2 =>
    have qent := tFlowMapEntry_suffix hent
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcomma := glit_suffix hcomma
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    rcases trace_flowMapEntry_toKey hent hp with hent2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · exact Or.inl (TFlowMapEntries.consEnd 0 tc _ _ _ _ _ _ hent2 hsep1b hcomma hsep2b)
        · exact Or.inr (sepResidue_widen (qcomma.trans (qsep1.trans qent)) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen qent (qsep2.trans qcomma) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qsep2.trans (qcomma.trans qsep1)) hres)
termination_by structural h

/-- `[142] ns-flow-map-entry` re-reads: eleven written forms of one
    key/value pair. -/
lemma trace_flowMapEntry_toKey {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    {ev : List Event} (h : TFlowMapEntry n c s s' ev) (hp : KeyPair c tc) :
    TFlowMapEntry 0 tc s s' ev ∨ SepResidue s s' := by
  match h with
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon hsep3 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tFlowNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    have qsep3 := sSeparate_suffix hsep3
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases trace_flowNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases sep_toKey hp hsep3 with hsep3b | hres
          · rcases trace_flowNode_toKey hv hp with hv2 | hres
            · exact Or.inl (TFlowMapEntry.explicitValue 0 tc _ _ _ _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon hsep3b hv2)
            · exact Or.inr (sepResidue_widen (qsep3.trans (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq))))) (List.suffix_refl _) hres)
          · exact Or.inr (sepResidue_widen (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq)))) qv hres)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) (qv.trans (qsep3.trans qcolon)) hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qv.trans (qsep3.trans (qcolon.trans qsep2))) hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep3.trans (qcolon.trans (qsep2.trans qk)))) hres)
  | .explicitEmpty _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tFlowNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases trace_flowNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · exact Or.inl (TFlowMapEntry.explicitEmpty 0 tc _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) qcolon hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qcolon.trans qsep2) hres)
    · exact Or.inr (sepResidue_widen qq (qcolon.trans (qsep2.trans qk)) hres)
  | .explicitKeyOnly _ _ _ _ _ _ _ hq hsep hk =>
    have qq := glit_suffix hq
    have qsep := sSeparate_suffix hsep
    have qk := tFlowNode_suffix hk
    rcases sep_toKey hp hsep with hsep2 | hres
    · rcases trace_flowNode_toKey hk hp with hk2 | hres
      · exact Or.inl (TFlowMapEntry.explicitKeyOnly 0 tc _ _ _ _ _ hq hsep2 hk2)
      · exact Or.inr (sepResidue_widen (qsep.trans qq) (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen qq qk hres)
  | .implicitValue _ _ _ _ _ _ _ _ _ _ hk hsep1 hcolon hsep2 hv =>
    have qk := tFlowNode_suffix hk
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := sSeparate_suffix hsep2
    have qv := tFlowNode_suffix hv
    rcases trace_flowNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sep_toKey hp hsep2 with hsep2b | hres
        · rcases trace_flowNode_toKey hv hp with hv2 | hres
          · exact Or.inl (TFlowMapEntry.implicitValue 0 tc _ _ _ _ _ _ _ _ hk2 hsep1b hcolon hsep2b hv2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qk))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qk)) qv hres)
      · exact Or.inr (sepResidue_widen qk (qv.trans (qsep2.trans qcolon)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qv.trans (qsep2.trans (qcolon.trans qsep1))) hres)
  | .implicitEmpty _ _ _ _ _ _ _ hk hsep hcolon =>
    have qk := tFlowNode_suffix hk
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    have qcolon := glit_suffix hcolon
    rcases trace_flowNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep with hsep2 | hres
      · exact Or.inl (TFlowMapEntry.implicitEmpty 0 tc _ _ _ _ _ hk2 hsep2 hcolon)
      · exact Or.inr (sepResidue_widen qk qcolon hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qcolon.trans qsep) hres)
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ hk hsep1 hcolon hsep2 hv =>
    have qk := tCFlowJsonNode_suffix hk
    have qsep1 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qv := tFlowNode_suffix hv
    rcases trace_scFlowJsonNode_toKey hk hp with hk2 | hres
    · rcases sepOpt_toKey hp hsep1 with hsep1b | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases trace_flowNode_toKey hv hp with hv2 | hres
          · exact Or.inl (TFlowMapEntry.jsonKeyAdjacentValue 0 tc _ _ _ _ _ _ _ _ hk2 hsep1b hcolon hsep2b hv2)
          · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qk))) (List.suffix_refl _) hres)
        · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qk)) qv hres)
      · exact Or.inr (sepResidue_widen qk (qv.trans (qsep2.trans qcolon)) hres)
    · exact Or.inr (sepResidue_widen (List.suffix_refl _) (qv.trans (qsep2.trans (qcolon.trans qsep1))) hres)
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ hq hsep1 hk hsep2 hcolon hsep3 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qk := tCFlowJsonNode_suffix hk
    have qsep2 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep2
    have qcolon := glit_suffix hcolon
    have qsep3 := gopt_suffix (fun _ _ => sSeparate_suffix) hsep3
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases trace_scFlowJsonNode_toKey hk hp with hk2 | hres
      · rcases sepOpt_toKey hp hsep2 with hsep2b | hres
        · rcases sepOpt_toKey hp hsep3 with hsep3b | hres
          · rcases trace_flowNode_toKey hv hp with hv2 | hres
            · exact Or.inl (TFlowMapEntry.explicitJsonKeyAdjacentValue 0 tc _ _ _ _ _ _ _ _ _ _ hq hsep1b hk2 hsep2b hcolon hsep3b hv2)
            · exact Or.inr (sepResidue_widen (qsep3.trans (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq))))) (List.suffix_refl _) hres)
          · exact Or.inr (sepResidue_widen (qcolon.trans (qsep2.trans (qk.trans (qsep1.trans qq)))) qv hres)
        · exact Or.inr (sepResidue_widen (qk.trans (qsep1.trans qq)) (qv.trans (qsep3.trans qcolon)) hres)
      · exact Or.inr (sepResidue_widen (qsep1.trans qq) (qv.trans (qsep3.trans (qcolon.trans qsep2))) hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep3.trans (qcolon.trans (qsep2.trans qk)))) hres)
  | .bareKey _ _ _ _ _ hk =>
    rcases trace_flowNode_toKey hk hp with hk2 | hres
    · exact Or.inl (TFlowMapEntry.bareKey 0 tc _ _ _ hk2)
    · exact Or.inr hres
  | .emptyKeyValue _ _ _ _ _ _ _ hcolon hsep hv =>
    have qcolon := glit_suffix hcolon
    have qsep := sSeparate_suffix hsep
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep with hsep2 | hres
    · rcases trace_flowNode_toKey hv hp with hv2 | hres
      · exact Or.inl (TFlowMapEntry.emptyKeyValue 0 tc _ _ _ _ _ hcolon hsep2 hv2)
      · exact Or.inr (sepResidue_widen (qsep.trans qcolon) (List.suffix_refl _) hres)
    · exact Or.inr (sepResidue_widen qcolon qv hres)
  | .emptyKeyEmpty _ _ _ _ hcolon =>
    exact Or.inl (TFlowMapEntry.emptyKeyEmpty 0 tc _ _ hcolon)
  | .explicitEmptyNodes _ _ _ _ _ hq hsep =>
    have qq := glit_suffix hq
    rcases sep_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowMapEntry.explicitEmptyNodes 0 tc _ _ _ hq hsep2)
    · exact Or.inr (sepResidue_widen qq (List.suffix_refl _) hres)
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ hq hsep1 hcolon hsep2 hv =>
    have qq := glit_suffix hq
    have qsep1 := sSeparate_suffix hsep1
    have qcolon := glit_suffix hcolon
    have qsep2 := sSeparate_suffix hsep2
    have qv := tFlowNode_suffix hv
    rcases sep_toKey hp hsep1 with hsep1b | hres
    · rcases sep_toKey hp hsep2 with hsep2b | hres
      · rcases trace_flowNode_toKey hv hp with hv2 | hres
        · exact Or.inl (TFlowMapEntry.explicitEmptyKeyValue 0 tc _ _ _ _ _ _ _ hq hsep1b hcolon hsep2b hv2)
        · exact Or.inr (sepResidue_widen (qsep2.trans (qcolon.trans (qsep1.trans qq))) (List.suffix_refl _) hres)
      · exact Or.inr (sepResidue_widen (qcolon.trans (qsep1.trans qq)) qv hres)
    · exact Or.inr (sepResidue_widen qq (qv.trans (qsep2.trans qcolon)) hres)
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ hq hsep hcolon =>
    have qq := glit_suffix hq
    have qcolon := glit_suffix hcolon
    rcases sep_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowMapEntry.explicitEmptyKeyEmpty 0 tc _ _ _ _ hq hsep2 hcolon)
    · exact Or.inr (sepResidue_widen qq qcolon hres)
termination_by structural h

end


lemma flowContent_key_or_residue {n : Nat} {s e : SurfPos} {ev : List Event}
    (h : TFlowContent n .flowOut s e ev) :
    TImplicitKey s e ev ∨ SepResidue s e := by
  rcases trace_flowContent_toKey h (tc := .blockKey) (Or.inl ⟨rfl, rfl⟩) with hk | hr
  · exact Or.inl (.jsonKey _ _ _ _ (.content _ _ _ _ _ hk) (.none _))
  · exact Or.inr hr

lemma flowContent_key_of_noResidue {n : Nat} {s e : SurfPos} {ev : List Event}
    (h : TFlowContent n .flowOut s e ev) (hn : ¬ SepResidue s e) :
    TImplicitKey s e ev := (flowContent_key_or_residue h).resolve_right hn

#print axioms flowContent_key_or_residue
#print axioms flowContent_key_of_noResidue
#print axioms trace_flowNode_toKey
end FlowTraceKeyResearch
