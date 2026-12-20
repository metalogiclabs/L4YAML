import L4YAML.Proofs.Serialization.TraceOf.Converse
namespace L4YAML.FlowValueReplay
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.ScannerShape L4YAML.Proofs.Serialization.TokenEvents
set_option maxHeartbeats 80000000
set_option maxRecDepth 32000
def streamInput := "?\n:[*x]:"
def ts := (scanFiltered streamInput).toOption.getD #[]
lemma filtered : scanFiltered streamInput = .ok ts := by
  have h : (scanFiltered streamInput).toOption.isSome = true := by decide +kernel
  unfold ts
  cases hf : scanFiltered streamInput with
  | ok => rfl
  | error => rw [hf] at h; contradiction
lemma state : TokenStateOk ts := (checkFrom_correct _ _).1 (by decide +kernel)
lemma shape : TokenGrammar ts := by
  have hm : tok ts 1 = some .blockMappingStart := by decide +kernel
  have hk : tok ts 2 = some .key := by decide +kernel
  have hk' : tok ts 3 = some .key := by decide +kernel
  have hc : tok ts 4 = some (.scalar ":[*x]" .plain) := by decide +kernel
  have hv : tok ts 5 = some .value := by decide +kernel
  have hb : tok ts 6 = some .blockEnd := by decide +kernel
  have he : tok ts 7 = some .streamEnd := by decide +kernel
  refine ⟨by decide +kernel,7, .stream_doc (m:=7) hm (by decide) (by decide) (by decide)
    (.document (.directives_nil (by rw [hm];rfl)) (by decide)
      (.inr ⟨by rw [hm];decide,rfl,rfl⟩)
      (.node (.props_none (by rw [hm];rfl)) (by intro h; omega)
        (.content_blockMap (.blockMap (k:=6) hm ?_ hb)))) (by decide) (by rw [he];decide)
      (.stream_end (.inl he)), by decide +kernel⟩
  refine .mapEntries_key (m:=3) hk (.keyEntry (m:=3) hk ?_ ?_) ?_
  · exact .node (.props_none (by change isProp (tok ts 3) = false;rw [hk'];rfl)) (by intro h;omega)
      (.content_empty (by change emptyFollower (tok ts 3) = true;rw [hk'];rfl))
  · exact .entryValue_none (by rw [hk']; decide) (by simp [show 3+1=4 from rfl,hc])
  refine .mapEntries_key (m:=6) hk' (.keyEntry (m:=5) hk' ?_ ?_) (.mapEntries_nil (by rw [hb];decide) (by rw [hb];decide))
  · exact .node (.props_none (by change isProp (tok ts 4) = false; rw [hc];rfl)) (by intro h;omega) (.content_scalar hc)
  · refine .entryValue_value hv ?_ ?_ (.node (.props_none ?_) (by intro h;omega) (.content_empty ?_))
    all_goals simp [ValuePropsOk,KeyLineOk,hb,isBlockStart,isProp,emptyFollower]
lemma parser_accepts : ∃ docs, parseYaml streamInput = .ok docs := by
  obtain ⟨docs,h⟩ := parseStream_accepts _ shape state
  exact ⟨docs.map YamlDocument.compose,by simp [parseYaml,parseYamlRaw,filtered,h]⟩
#print axioms parser_accepts
end L4YAML.FlowValueReplay
