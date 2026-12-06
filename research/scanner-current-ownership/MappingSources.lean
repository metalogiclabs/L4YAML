module
public import MapSource
public import PreprocessRows
public import FrozenMapSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML L4YAML.Surface L4YAML.Scanner

/-- One original whole-map context for every non-sentinel current mapping
    row. This is only the map-source component of B: current histories,
    sequence roles, active syntax and event coupling are not encoded here. -/
def MappingSources (start : SurfPos) (sc : ScannerState) : Prop :=
  ∀ level : Fin sc.indents.size, 0 ≤ sc.indents[level].column →
    sc.indents[level].isSequence = false → ∃ first, MapSource start first sc level

lemma MappingSources.seed (input : String) :
    MappingSources ⟨input.toList,0⟩ (StreamBridge.scanSeed input) := by
  have indents : (StreamBridge.scanSeed input).indents = #[{column := -1,isSequence := false}] := by
    unfold StreamBridge.scanSeed
    split
    · rw [L4YAML.Proofs.DirectiveRuns.consumeBOM_indents]
      rfl
    · rfl
  intro level nonnegative _
  have size : (StreamBridge.scanSeed input).indents.size = 1 := by rw [indents]; rfl
  have bound : level.val < 1 := Nat.lt_of_lt_of_le level.isLt (Nat.le_of_eq size)
  have index : level.val = 0 := by omega
  have column : (StreamBridge.scanSeed input).indents[level].column = -1 := by
    simp only [indents]
    simp [index]
  omega

/-- Reindex every surviving real mapping row under exact stack equality.
    No caller-provided list of map rows or owner columns is maintained. -/
lemma MappingSources.transport {start : SurfPos} {before after : ScannerState}
    (sources : MappingSources start before) (indents : after.indents = before.indents)
    (cover : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) : MappingSources start after := by
  intro level nonnegative mapping
  let old : Fin before.indents.size := ⟨level.val,by rw [← indents]; exact level.isLt⟩
  have row : after.indents[level] = before.indents[old] := by simp only [indents]; rfl
  obtain ⟨first,source⟩ := sources old (row ▸ nonnegative) (row ▸ mapping)
  exact ⟨first,source.reindex row (fun c mark _ => cover c mark)⟩

/-- Restrict the family to real surviving rows; its queried ancestor marks
    are likewise restricted from the actual before state. -/
lemma MappingSources.restrict {start : SurfPos} {before after : ScannerState}
    (sources : MappingSources start before) (rows : RowsFrom after before)
    (cover : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) : MappingSources start after := by
  intro level nonnegative mapping
  have found := rows level.val after.indents[level] (Array.getElem?_eq_getElem level.isLt)
  have bound := (Array.getElem?_eq_some_iff.mp found).1
  let old : Fin before.indents.size := ⟨level.val,bound⟩
  have row : after.indents[level] = before.indents[old] := by
    have actual : before.indents[old.val]? = some after.indents[level] := found
    rw [Array.getElem?_eq_getElem old.isLt] at actual
    exact (Option.some.inj actual).symm
  obtain ⟨first,source⟩ := sources old (row ▸ nonnegative) (row ▸ mapping)
  exact ⟨first,source.reindex row (fun c mark _ => cover c mark)⟩

lemma MappingSources.preprocess {start : SurfPos} {before after : ScannerState} {c : Char}
    (sources : MappingSources start before)
    (step : scanNextToken_preprocess before = .ok (some (after,c))) : MappingSources start after :=
  sources.restrict (preprocess_rows step) (fun _ mark =>
    (L4YAML.Proofs.RegisterWitness.preprocess_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem mark)

lemma MappingSources.flow_step {start : SurfPos} {before after : ScannerState}
    (sources : MappingSources start before) (flow : before.inFlow = true)
    (step : scanNextToken before = .ok (some after)) : MappingSources start after := by
  have indents := L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow before after flow step
  have marks := flow_step_pendingKeys before after flow step
  apply sources.transport indents
  intro column member
  simpa only [L4YAML.Proofs.RegisterWitness.markedCols,ScannerState.indentColumns,indents,marks] using member

/-- Universal preservation of all original mapping contexts when a real
    block question reuses its existing top row. A newly pushed mapping row
    still requires its source constructor from the active parent phase. -/
lemma MappingSources.scanKey_noPush {start : SurfPos} {before after : ScannerState}
    (sources : MappingSources start before)
    (block : before.inFlow = false) (step : scanKey before = .ok after)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (atTop : before.currentIndent = (before.col : Int)) : MappingSources start after := by
  have indents : after.indents = before.indents := by
    rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents block step]
    unfold pushMappingIndent
    simp [atTop]
  intro level nonnegative mapping
  let old : Fin before.indents.size := ⟨level.val,by rw [← indents]; exact level.isLt⟩
  have row : after.indents[level] = before.indents[old] := by simp only [indents]; rfl
  obtain ⟨first,source⟩ := sources old (row ▸ nonnegative) (row ▸ mapping)
  have top := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last base.size_pos
  have lastLt : before.indents.size-1 < before.indents.size := by have := base.size_pos; omega
  have lower := L4YAML.Proofs.IndentStackMono.MonoArr.le_last mono
    (before.indents.size-1) (by have := base.size_pos; omega) old.val old.isLt (by omega)
  change before.indents[old].column ≤ (before.indents[before.indents.size-1]'lastLt).column at lower
  rw [← top,atTop] at lower
  have bound : width before old ≤ before.col := by
    have positive : 0 ≤ before.indents[old].column := row ▸ nonnegative
    unfold width
    omega
  exact ⟨first,source.scanKey block step slots base (Int.le_of_eq atTop) rfl bound⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
end
