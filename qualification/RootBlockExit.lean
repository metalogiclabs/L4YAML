import RootDepthBasis
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.RootBoundaryGuards
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.TokenGrammar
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

/-- Retroactive key insertion may open a block but never closes one.
Consequently a zero-depth final cut was already zero at each earlier
scanner state containing that cut. -/
lemma prefix_block_depth_monotone {a b : Array (Positioned YamlToken)}
    (hs : SlotTransport a b) (n : Nat) (hn : n ≤ a.size) :
    df a 0 n ≤ df b 0 n := by
  induction n with
  | zero => simp
  | succ i ih =>
    have hia : i < a.size := by omega
    obtain ⟨hsize,hkeep⟩ := hs
    have hib : i < b.size := by omega
    have h1 := ih (by omega)
    have hwa : wt (tok a i) ≤ wt (tok b i) := by
      unfold tok
      rw [Array.getElem?_eq_getElem hia,Array.getElem?_eq_getElem hib]
      simp only [Option.map_some]
      rcases hkeep i hia with he | ⟨hph,hkey | hmap⟩
      · rw [he]; omega
      · rw [hph,hkey]; decide
      · rw [hph,hmap]; decide
    rw [df_add a (Nat.zero_le i) (Nat.le_succ i),df_one,
      df_add b (Nat.zero_le i) (Nat.le_succ i),df_one]
    omega

#print axioms prefix_block_depth_monotone
#print axioms root_unwind_marker_append
end L4YAML.Tests.Guards.RootBlockExit
