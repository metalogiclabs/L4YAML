import MapSourcePair
import MappingSources
import QuestionMappingSources
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Every actual non-sentinel mapping row has BOTH original contexts.
    No independent stack, column list or historical scanner is stored. -/
def MappingSourcePairs (start : SurfPos) (sc : ScannerState) : Prop :=
  ∀ level : Fin sc.indents.size, 0 ≤ sc.indents[level].column →
    sc.indents[level].isSequence = false → ∃ first prior, MapSourcePair start first prior sc level

lemma MappingSourcePairs.surface {start : SurfPos} {sc : ScannerState}
    (sources : MappingSourcePairs start sc) : MappingSources start sc := by
  intro level nonnegative mapping
  obtain ⟨first,_,pair⟩ := sources level nonnegative mapping
  exact ⟨first,pair.surface⟩

lemma MapSourcePair.scanKey {start first : SurfPos} {prior : List SerializationWellFormed.Event}
    {before after : ScannerState} {old : Fin before.indents.size} {next : Fin after.indents.size}
    (source : MapSourcePair start first prior before old)
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (top : before.currentIndent ≤ (before.col : Int))
    (sameIndex : next.val = old.val) (bound : width before old ≤ before.col) :
    MapSourcePair start first prior after next := by
  have actual := scanKey_existing_row block step old.val old.isLt
  have row : after.indents[next] = before.indents[old] := by
    have found : after.indents[next.val]? = some before.indents[old] :=
      (congrArg (fun i => after.indents[i]?) sameIndex).trans actual
    rw [Array.getElem?_eq_getElem next.isLt] at found
    exact Option.some.inj found
  have widths : width after next = width before old := by simp only [width,row]
  exact ⟨source.surface.scanKey block step slots base top sameIndex bound,
    fun e events body => source.trace e events (widths ▸ body)⟩

lemma MappingSourcePairs.scanKey_old {start : SurfPos} {before after : ScannerState}
    (sources : MappingSourcePairs start before) (block : before.inFlow = false)
    (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (top : before.currentIndent ≤ (before.col : Int))
    (level : Fin after.indents.size) (oldBound : level.val < before.indents.size)
    (nonnegative : 0 ≤ after.indents[level].column)
    (mapping : after.indents[level].isSequence = false) :
    ∃ first prior, MapSourcePair start first prior after level := by
  let old : Fin before.indents.size := ⟨level.val,oldBound⟩
  have actual := scanKey_existing_row block step old.val old.isLt
  have row : after.indents[level] = before.indents[old] := by
    change after.indents[level.val]? = some before.indents[old] at actual
    rw [Array.getElem?_eq_getElem level.isLt] at actual
    exact Option.some.inj actual
  obtain ⟨first,prior,source⟩ := sources old (row ▸ nonnegative) (row ▸ mapping)
  have lower := row_le_top mono base old
  have positive := source.surface.nonnegative
  have bound : width before old ≤ before.col := by unfold width; omega
  exact ⟨first,prior,source.scanKey block step slots base top rfl bound⟩

lemma MappingSourcePairs.scanKey_noPush {start : SurfPos} {before after : ScannerState}
    (sources : MappingSourcePairs start before) (block : before.inFlow = false)
    (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (atTop : before.currentIndent = (before.col : Int)) : MappingSourcePairs start after := by
  have arrays : after.indents = before.indents := by
    rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents block step]
    unfold pushMappingIndent
    simp [atTop]
  intro level nonnegative mapping
  exact sources.scanKey_old block step slots base mono (Int.le_of_eq atTop) level
    (by rw [← arrays]; exact level.isLt) nonnegative mapping

lemma MappingSourcePairs.seed (input : String) :
    MappingSourcePairs ⟨input.toList,0⟩ (StreamBridge.scanSeed input) := by
  have indents : (StreamBridge.scanSeed input).indents = #[{column := -1,isSequence := false}] := by
    unfold StreamBridge.scanSeed
    split
    · rw [L4YAML.Proofs.DirectiveRuns.consumeBOM_indents]; rfl
    · rfl
  intro level nonnegative _
  have bound : level.val < 1 := by simpa only [indents,Array.size_singleton] using level.isLt
  have index : level.val = 0 := by omega
  have column : (StreamBridge.scanSeed input).indents[level].column = -1 := by simp [indents,index]
  omega

/-- Actual surviving rows and actual surviving marks restrict BOTH
    source families together; their original first positions stay paired. -/
lemma MappingSourcePairs.restrict {start : SurfPos} {before after : ScannerState}
    (sources : MappingSourcePairs start before) (rows : RowsFrom after before)
    (marks : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) : MappingSourcePairs start after := by
  intro level nonnegative mapping
  have found := rows level.val after.indents[level] (Array.getElem?_eq_getElem level.isLt)
  have bound := (Array.getElem?_eq_some_iff.mp found).1
  let old : Fin before.indents.size := ⟨level.val,bound⟩
  have row : after.indents[level] = before.indents[old] := by
    have actual : before.indents[old.val]? = some after.indents[level] := found
    rw [Array.getElem?_eq_getElem old.isLt] at actual
    exact (Option.some.inj actual).symm
  obtain ⟨first,prior,pair⟩ := sources old (row ▸ nonnegative) (row ▸ mapping)
  exact ⟨first,prior,pair.reindex row (fun c member _ => marks c member)⟩

lemma MappingSourcePairs.preprocess {start : SurfPos} {before after : ScannerState} {c : Char}
    (sources : MappingSourcePairs start before)
    (step : scanNextToken_preprocess before = .ok (some (after,c))) : MappingSourcePairs start after :=
  sources.restrict (preprocess_rows step) (fun _ member =>
    (L4YAML.Proofs.RegisterWitness.preprocess_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem member)

lemma MappingSourcePairs.flow_dispatch {start : SurfPos} {before after : ScannerState} {c : Char}
    (sources : MappingSourcePairs start before)
    (step : scanNextToken_dispatchFlowIndicators before c = .ok (some after)) : MappingSourcePairs start after := by
  have indents := L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents step
  have pending := L4YAML.Proofs.PendingKeysStable.dispatchFlowIndicators_preserves_pendingKeys step
  apply sources.restrict (RowsFrom.of_eq indents)
  intro column member
  simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,indents,pending] using member

lemma MappingSourcePairs.flow_step {start : SurfPos} {before after : ScannerState}
    (sources : MappingSourcePairs start before) (flow : before.inFlow = true)
    (step : scanNextToken before = .ok (some after)) : MappingSourcePairs start after := by
  have indents := L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after flow step
  have pending := flow_step_pendingKeys before after flow step
  apply sources.restrict (RowsFrom.of_eq indents)
  intro column member
  simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,indents,pending] using member

/-- An arbitrary actual first-close path preserves the paired original
    contexts at EVERY current mapping row, not just one selected example. -/
lemma MappingSourcePairs.flow_path {start : SurfPos} {before after : ScannerState}
    (sources : MappingSourcePairs start before) (positive : 1 ≤ before.flowLevel)
    (path : FlowClosePath before after) : MappingSourcePairs start after := by
  induction path with
  | @close before after step zero =>
    exact sources.flow_step
      (L4YAML.Proofs.StreamAccum.inFlow_of_flowLevel_eq (show before.flowLevel = (before.flowLevel-1)+1 by omega)) step
  | @step before next after step nextPositive rest ih =>
    exact ih (sources.flow_step
      (L4YAML.Proofs.StreamAccum.inFlow_of_flowLevel_eq (show before.flowLevel = (before.flowLevel-1)+1 by omega)) step) nextPositive

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
