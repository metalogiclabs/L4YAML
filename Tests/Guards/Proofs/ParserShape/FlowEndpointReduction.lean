import Tests.Guards.Proofs.ParserShape.FlowLoopNoSeparator
import Tests.Guards.Proofs.ParserShape.FlowCloseReduction
import Tests.Guards.Proofs.ParserShape.TypedStackSpan
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Tests.Guards.FlowInterior
open L4YAML.Tests.Guards.FlowLoopNoSeparator
open L4YAML.Tests.Guards.FlowCloseReduction

namespace L4YAML.Tests.Guards.FlowEndpointReduction

/-- A normal, sufficiently fuelled flow-loop return on scanner output cannot
be an end-of-input, block collection opener, or separator. The remaining
obligation is that this endpoint is a close, and of the right type. -/
def Endpoint (ts : Array (Positioned YamlToken)) (q : ParseState) : Prop :=
  q.tokens = ts ∧ q.pos < ts.size - 1 ∧
    q.peek? ≠ some .blockSequenceStart ∧ q.peek? ≠ some .blockMappingStart ∧
    q.peek? ≠ some .streamEnd ∧ q.peek? ≠ some .flowEntry

lemma seq_endpoint {input : String} {ts : Array (Positioned YamlToken)}
    {p q : ParseState} {k : Nat} {items : Array YamlValue}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : p.peek? = some .flowSequenceStart) (hf : Bound p.advance k 6)
    (h : parseFlowSequenceLoop p.advance k #[] = .ok (items,q)) : Endpoint ts q := by
  obtain ⟨hqt,hpos,hseq,hmap,hend⟩ := seq_interior hs ht hp k items h
  have he : Enough p.advance k (#[] : Array YamlValue).size := by
    unfold Bound rem at hf
    unfold Enough
    simp only [Array.size_empty, ↓reduceIte]
    omega
  exact ⟨hqt,hpos,hseq,hmap,hend,seq_noSeparator _ _ _ _ _ he h⟩

lemma map_endpoint {input : String} {ts : Array (Positioned YamlToken)}
    {p q : ParseState} {k : Nat} {items : Array (YamlValue × YamlValue)}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : p.peek? = some .flowMappingStart) (hf : Bound p.advance k 6)
    (h : parseFlowMappingLoop p.advance k #[] = .ok (items,q)) : Endpoint ts q := by
  obtain ⟨hqt,hpos,hseq,hmap,hend⟩ := map_interior hs ht hp k items h
  have he : Enough p.advance k (#[] : Array (YamlValue × YamlValue)).size := by
    unfold Bound rem at hf
    unfold Enough
    simp only [Array.size_empty, ↓reduceIte]
    omega
  exact ⟨hqt,hpos,hseq,hmap,hend,map_noSeparator _ _ _ _ _ he h⟩

end L4YAML.Tests.Guards.FlowEndpointReduction
