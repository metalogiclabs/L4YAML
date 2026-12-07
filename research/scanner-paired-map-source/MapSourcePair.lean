import MapHistoryAdvance
import MapSourceValueTransport
import MapSourceFlowPath
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Both original whole-map contexts share one first position and actual
    current scanner row. This is a B/BF component, not the whole invariant. -/
structure MapSourcePair (start first : SurfPos) (prior : List Event)
    (sc : ScannerState) (level : Fin sc.indents.size) : Prop where
  surface : MapSource start first sc level
  trace : ∀ ending events, TCompactMap (width sc level) first ending events →
    TLYamlStream start ending (prior ++ events)

lemma MapSourcePair.reindex {start first : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {next : Fin after.indents.size}
    (source : MapSourcePair start first prior before old)
    (row : after.indents[next] = before.indents[old])
    (marks : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      column < width after next → column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    MapSourcePair start first prior after next := by
  have widths : width after next = width before old := by simp only [width,row]
  exact ⟨source.surface.reindex row marks,fun e ev body => source.trace e ev (widths ▸ body)⟩

/-- Fold the SAME completed history into both original contexts. There is
    no after-source premise and no independent source chosen on either side. -/
lemma MapSourcePair.after_history {start first current : SurfPos} {prior past : List Event}
    {sc : ScannerState} {level : Fin sc.indents.size}
    (source : MapSourcePair start first prior sc level)
    (surface : MapPrefix sc level first current)
    (trace : TMapPrefix (width sc level) first current past) :
    MapSourcePair start current (prior ++ past) sc level :=
  ⟨source.surface.after_history surface,trace_context_after_history source.trace trace⟩

lemma MapSourcePair.preprocess {start first : SurfPos} {prior : List Event}
    {before after : ScannerState} {c : Char}
    {old : Fin before.indents.size} {next : Fin after.indents.size}
    (source : MapSourcePair start first prior before old)
    (step : scanNextToken_preprocess before = .ok (some (after,c)))
    (row : after.indents[next] = before.indents[old]) : MapSourcePair start first prior after next := by
  have widths : width after next = width before old := by simp only [width,row]
  exact ⟨source.surface.preprocess step row,fun e ev body => source.trace e ev (widths ▸ body)⟩

lemma MapSourcePair.scanValue {start first : SurfPos} {prior : List Event}
    {before after : ScannerState} {old : Fin before.indents.size} {next : Fin after.indents.size}
    (source : MapSourcePair start first prior before old)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (step : scanValue before = .ok after)
    (row : after.indents[next] = before.indents[old]) : MapSourcePair start first prior after next := by
  have widths : width after next = width before old := by simp only [width,row]
  exact ⟨source.surface.scanValue slots step row,fun e ev body => source.trace e ev (widths ▸ body)⟩

/-- One question consumes the pair as its enclosing mapping source.
    The S parent supplies proper ancestor owners; the T parent retains the
    exact assurance prefix of that same map. -/
lemma MapSourcePair.question_parent {start first question slot : SurfPos} {prior past : List Event}
    {sc : ScannerState} {level : Fin sc.indents.size}
    (source : MapSourcePair start first prior sc level)
    (mapping : sc.indents[level].isSequence = false)
    (surface : MapPrefix sc level first question)
    (trace : TMapPrefix (width sc level) first question past)
    (token : GLit '?' question slot) :
    ParentSlot start slot sc level ∧
      ∀ ending events, TBlockIndented (width sc level) .blockOut slot ending events →
        TLYamlStream start ending ((prior ++ past) ++ events) := by
  refine ⟨source.surface.question mapping surface token,?_⟩
  intro e ev key
  have body : TCompactMap (width sc level) question e ev := by
    simpa using TCompactMap.mk _ _ _ _ _ _ (.explicitEmpty _ _ _ _ _ token key) (.nil _ _)
  exact (source.after_history surface trace).trace e ev body

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
