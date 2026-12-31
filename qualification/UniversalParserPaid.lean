import UniversalShape27
import FuelClosure
import AliasFrontier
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
  shapeAt_of_refusal fun input tokens e hs hp he ht _ hw => by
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

/-- Recombine exact prior payer proofs with the new flow-closer proof on one
unchanged source revision. No upstream payer list modification. -/
lemma three_payable : ShapeAt 27 ∧ ShapeAt 28 ∧ ShapeAt 41 :=
  ⟨UniversalShape27.shape27,shapeAt_28,shapeAt_41⟩

#print axioms shapeAt_28
#print axioms shapeAt_41
#print axioms three_payable
end L4YAML.Tests.Guards.UniversalParserPaid

open Lean Elab Command Meta in
run_cmd do
  let a ← liftCoreM (collectAxioms ``L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_41)
  let b ← liftCoreM (collectAxioms ``L4YAML.Tests.Guards.IffGapCensus.shapeAt_39)
  let c ← liftCoreM (collectAxioms ``L4YAML.Tests.Guards.IffGapCensus.shapeAt_31)
  let union := b ++ c
  let extra := a.filter (fun n => !union.contains n)
  logInfo m!"shape.41 axioms={a.size}; outside existing shape.31/39={extra.size}"
  unless extra.isEmpty do throwError "new axiom dependency: {extra}"
  let fuel ← liftCoreM (collectAxioms ``L4YAML.Tests.Guards.UniversalParserPaid.shapeAt_28)
  unless fuel.all (fun n => [``propext,``Classical.choice,``Quot.sound].contains n) do
    throwError "nonstandard fuel axiom: {fuel}"
  let all ← liftCoreM (collectAxioms ``L4YAML.Tests.Guards.UniversalParserPaid.three_payable)
  let sh27 ← liftCoreM (collectAxioms ``L4YAML.Tests.Guards.UniversalShape27.shape27)
  let extraAll := all.filter (fun n => !(union ++ sh27 ++ fuel).contains n)
  unless extraAll.isEmpty do throwError "new combined axiom: {extraAll}"
  logInfo m!"combined new axioms={extraAll.size}"
