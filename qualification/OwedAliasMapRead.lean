import OwedAliasValueRead
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.OwedAliasMapRead

lemma json_not_star {n : Nat} {c : YamlContext} {q b : SurfPos} {e : List Event}
    (h : TCFlowJsonNode n c q b e) (hs : q.chars.head? = some '*') : False := by
  rcases jsonNode_head h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | h
  · simp at hs
  · simp at hs
  · obtain ⟨cs,col⟩ := q
    cases cs with
    | nil => cases hs
    | cons x r =>
      obtain rfl : x = '*' := by simpa using hs
      exact contentHead_not_star h

lemma eshape_alias_key {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event}
    (h : EShape n c a b e) (hs : a.chars.head? = some '*') : KShape n c a b e := by
  cases h with
  | k h => exact h
  | quest h _ _ => cases h; simp at hs
  | colon h _ => cases h; simp at hs

lemma map_alias_entry {n : Nat} {c : YamlContext} {i : String} {q : ScannerState}
    {a a' b : SurfPos} {e : List Event} {name : String}
    (hn : (realToks q).head?.map (·.val) = some (.alias name))
    (hs : a.chars.head? = some '*') (hal : SCNsAliasNode a a')
    (h : TFlowMapEntry n c a b e) : ∃ e', (FlowEntry n c i q false).1 a' b e' := by
  have hjson : jsonLast i q = false := by
    unfold jsonLast
    cases ht : (realToks q).head? with
    | none => simp [ht] at hn
    | some t =>
      rw [ht] at hn
      simp only [Option.map_some,Option.some.injEq] at hn
      simp [hn]
  have he : (FlowEntry n c i q false).1 =
      OptT (TSeq (OSep n c) (TSeq (Lift (GLit ':'))
        (OptT (TSeq (Lift (SSeparate n c)) (TFlowNode n c))))) := by
    simp [FlowEntry,hn,finished,hjson]
  rw [he]
  cases eshape_alias_key (mapEntry_shape h) hs with
  | node hnode =>
    have heq := alias_det hal (alias_of_node hnode hs)
    subst heq
    exact ⟨[],.left _ _ _ ⟨rfl,rfl⟩⟩
  | key hnode hsep hcolon htail =>
    have heq := alias_det hal (alias_of_node hnode hs)
    subst heq
    rcases htail with ⟨rfl,rfl⟩ | ⟨u,hu,hv⟩
    · exact ⟨[],.right _ _ _ (.mk _ _ _ [] _ ⟨hsep,rfl⟩ (.mk _ _ _ [] _ ⟨hcolon,rfl⟩ (.left _ _ _ ⟨rfl,rfl⟩)))⟩
    · exact ⟨_,.right _ _ _ (.mk _ _ _ [] _ ⟨hsep,rfl⟩ (.mk _ _ _ [] _ ⟨hcolon,rfl⟩
        (.right _ _ _ (.mk _ _ _ [] _ ⟨hu,rfl⟩ hv))))⟩
  | jkey hnode _ _ _ _ => exact (json_not_star hnode hs).elim

lemma flowInner_alias_map_entry {n : Nat} {c : YamlContext} {i : String} {s q : ScannerState}
    {st : List Bool} {a b a' : SurfPos} {e : List Event} {name : String}
    (hv : let v := (realToks s).head?.map (·.val); v = some .flowMappingStart ∨ v = some .flowEntry)
    (hn : (realToks q).head?.map (·.val) = some (.alias name))
    (hs : (skipSep a).chars.head? = some '*') (hal : SCNsAliasNode (skipSep a) a')
    (h : FlowInner n c i s (false :: st) a b e) :
    ∃ e', FlowInner n c i q (false :: st) a' b e' := by
  have hentry : FlowEntry n c i s false =
      (TSeq (OSep n c) (TFlowMapEntry n c), TSeq (OSep n c) (Close false)) := by
    rcases hv with he | he <;> simp [FlowEntry,he]
  cases h; rename_i m e₁ e₂ hh ho
  suffices H : ∃ e', TAlt (TSeq (FlowEntry n c i q false).1 (FlowTail n c false))
      (FlowEntry n c i q false).2 a' m e' from ⟨_,.mk _ m _ _ _ H.choose_spec ho⟩
  rw [hentry] at hh
  cases hh with
  | right _ _ _ h =>
    cases h; rename_i hsep hcl
    obtain ⟨hclose,_⟩ := close_start hcl
    have hq := gopt_sep_det hsep.1 (estop_sepStop hclose)
    rw [←hq] at hs
    cases hcl.1; simp at hs
  | left _ _ _ h =>
    cases h; rename_i hent htail
    cases hent; rename_i hsep hmap
    have he := gopt_sep_det hsep.1 (eshape_sepStop (mapEntry_shape hmap))
    obtain ⟨e',hmap'⟩ := map_alias_entry hn (he ▸ hs) (he ▸ hal) hmap
    exact ⟨_,.left _ _ _ (.mk _ _ _ _ _ hmap' htail)⟩

#print axioms map_alias_entry
#print axioms flowInner_alias_map_entry
end L4YAML.Tests.Guards.OwedAliasMapRead
