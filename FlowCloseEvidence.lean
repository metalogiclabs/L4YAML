import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

-- Exact original transition premises, not a strengthened contract.
lemma flowClose_first_original {KR : ScannerState → Prop} {input : String}
    (sc s' : ScannerState) (h : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (h0 : s'.flowLevel = 0)
    (_hD : Depth0 ⟨input.toList, 0⟩ s') (_hR : KR sc) :
    s'.col = 0 ∧ s'.simpleKeyAllowed = false → TFrames0 ⟨input.toList, 0⟩ s' :=
  framesColonGap_flowClose_first h h1 h0

#print axioms flow_dispatch_close_provenance
#print axioms scanNextToken_close_provenance
#print axioms scanNextToken_close_col_ne_zero
#print axioms framesColonGap_flowClose_first
#print axioms flowClose_first_original
