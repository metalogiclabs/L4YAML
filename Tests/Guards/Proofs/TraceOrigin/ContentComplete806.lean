import Tests.Guards.Proofs.TraceOrigin.AliasBoundedTransport
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.ContentFrontierClosure L4YAML.Tests.Guards.AliasBoundedTransport
open L4YAML.Tests.Guards.PropertyDoubleOrigin L4YAML.Tests.Guards.CloseKeyRoute
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.TraceSidesCensus
namespace L4YAML.Tests.Guards.ContentComplete806

/-- The exact bounded predicate in the proposed item 931 source. -/
lemma alias_on_prop_transport_actual {input : String} {s p t : ScannerState}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,'*')))
    (hc : ContentStep p t '*') (hr : p.currentIndent < (p.col : Int))
    (hpl : PropLast s) : AliasOnProp s p '*' := by
  obtain ⟨hd,h⟩ := propLast_right_bounded B hp hc hr hpl
  exact ⟨hd,rfl,h⟩

/-- Once item 931's proposed producer is present, the entire original
content side is paid universally. The other cases were excluded by native
scanner lemmas; the remaining bounded alias case is precisely its producer. -/
lemma sideContentRest_complete_806 (input : String) : SideContentRest input := by
  intro s t p c B hz hp hg hb hc hn ho
  have hAlias : AliasOnProp s p c := content_owed_alias_exclusion_complete B hp hc hn ho
  rcases ho with ⟨_,_,_,_,_,_,hno⟩ | ⟨hle,hres⟩
  · exact hno hAlias
  · exact content_left_residue_refuted B hp hc hle hres

/-- With the corrected indicator fold and item 931's alias producer,
the trace leaf has only the common key carrier as its unresolved theorem. -/
lemma traceAll_of_key_only_806 (hkey : SideAll RemainingKeyDemand) : TraceAll :=
  traceAll_of_content_and_key (fun i _ _ _ => sideContentRest_complete_806 i) hkey

#print axioms alias_on_prop_transport_actual
#print axioms sideContentRest_complete_806
#print axioms traceAll_of_key_only_806
end L4YAML.Tests.Guards.ContentComplete806
