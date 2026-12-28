import PropertyDoubleOrigin
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.KeySlot L4YAML.Proofs.CursorReplay
open L4YAML.Tests.Guards.IndicatorKindClosure L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.PropertyDoubleOrigin
namespace L4YAML.Tests.Guards.ContentFrontierClosure
set_option maxHeartbeats 4000000

/-- A successful property step at block depth leaves its last property's
line, its flags down, and no directives allowed. -/
lemma property_flags_of_prefix {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hdp : s.directivesPresent = false) (hpl : PropLast s) :
    s.needIndentCheck = false ∧ s.simpleKeyAllowed = false ∧ s.allowDirectives = false := by
  obtain ⟨prev,q,c,path,h0,hq,_,hcs,hc⟩ := property_step_of_prefix path h0 hdp hpl
  have hnf : q.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hq,h0]; rfl
  have hpk : (adOf q).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hq
  obtain ⟨hn,hsk⟩ := dispatchContent_prop_flags hpk hcs.2.2 hc
  have ha : (adOf q).allowDirectives = false := allowDirectives_update_false q
  refine ⟨?_,hsk,(L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ hcs.2.2).trans ha⟩
  rw [hn]
  unfold adOf; split <;> exact preprocess_nic_false_of_noflow prev q c hq hnf


#print axioms property_flags_of_prefix
end L4YAML.Tests.Guards.ContentFrontierClosure
