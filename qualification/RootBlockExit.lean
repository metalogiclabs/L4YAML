import RootDepthBasis
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.RootBoundaryGuards
namespace L4YAML.Tests.Guards.RootBlockExit

/-- If preprocessing has closed the last block frame, the next successful
dispatcher can append only the actual document marker. No new node or
collection can be inserted after the root-closing blockEnd. -/
lemma root_unwind_marker_append {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hs : 1 < s.indents.size) (hp : p.indents.size ≤ 1) :
    ∃ t : Positioned YamlToken, q.tokens = p.tokens.push t ∧
      (t.val = .documentStart ∨ t.val = .documentEnd) := by
  have hu : unwindIndents p (-1) = p := unwindIndents_of_size_le_one hp
  rcases root_unwind_dispatch path hpre hstep hs hp with ⟨_,rfl⟩ | ⟨_,he⟩
  · refine ⟨⟨p.currentPos,.documentStart,p.currentPos⟩,?_,.inl rfl⟩
    simp [scanDocumentStart,hu,advanceN_preserves_tokens,ScannerState.emit,ScannerState.currentPos]
  · refine ⟨⟨p.currentPos,.documentEnd,p.currentPos⟩,?_,.inr rfl⟩
    rw [scanDocumentEnd_tokens_eq p q he,hu]
    rfl

#print axioms root_unwind_marker_append
end L4YAML.Tests.Guards.RootBlockExit
