import Tests.Guards.Proofs.ParserShape.UniversalShape27
import Tests.Guards.Proofs.ParserShape.FuelClosure
import Tests.Guards.Proofs.ParserShape.AliasFrontier
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TokenEvents L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
namespace L4YAML.Tests.Guards.UniversalParserPaid
lemma shapeAt_28 : ShapeAt 28 :=
  fun _ tokens e _ hp he => (FuelClosure.parseStream_noFuelError tokens false e hp he).elim

lemma shapeAt_41 : ShapeAt 41 :=
  fun input tokens e hs hp he ht _ hw => by
    exfalso
    obtain ⟨B, BF, gt⟩ := ht
    cases h : scan input with
    | error e' => simp [scanFiltered, h] at hs
    | ok raw =>
      have hr := AliasFrontier.refused
        (L4YAML.Proofs.StreamShape.scanFiltered_PropsShaped input tokens hs)
        (L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_DirectivesClosed input tokens hs) hp he
      have hf : tokens = raw.filter fun t => t.val != .placeholder := by
        simpa [scanFiltered, h] using hs.symm
      subst hf
      rw [tokenEvents_filter_placeholder] at hr
      have hc := (serializationWellFormed_iff_check _).1 (hw _ (scan_trace_of_gap input raw gt h))
      rw [hc] at hr
      exact nomatch hr
end L4YAML.Tests.Guards.UniversalParserPaid
