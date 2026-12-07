import FreshEmptyRoute
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The two existing source families at the SAME real row and map origin.
    Completed history is absorbed into these contexts, never discarded
    into a stream-only closure. No duplicate scanner stack is maintained. -/
structure PairedMapSource (start first : SurfPos) (sc : ScannerState)
    (level : Fin sc.indents.size) (prior : List Event) : Prop where
  surface : MapSource start first sc level
  trace : ∀ ending events, TCompactMap (width sc level) first ending events →
    TLYamlStream start ending (prior ++ events)

lemma PairedMapSource.after_history {start first current : SurfPos} {sc : ScannerState}
    {level : Fin sc.indents.size} {prior past : List Event}
    (original : PairedMapSource start first sc level prior)
    (surface : MapPrefix sc level first current)
    (trace : TMapPrefix (width sc level) first current past) :
    PairedMapSource start current sc level (prior ++ past) :=
  ⟨original.surface.after_history surface, trace_context_after_history original.trace trace⟩

lemma PairedMapSource.reindex {start first : SurfPos} {before after : ScannerState}
    {old : Fin before.indents.size} {level : Fin after.indents.size} {prior : List Event}
    (original : PairedMapSource start first before old prior)
    (row : after.indents[level] = before.indents[old])
    (cover : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      column < width after level → column ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    PairedMapSource start first after level prior := by
  refine ⟨original.surface.reindex row cover,?_⟩
  intro ending events body
  exact original.trace ending events (by simpa only [width,row] using body)

lemma PairedMapSource.preprocess {start first : SurfPos} {before prep : ScannerState}
    {old : Fin before.indents.size} {level : Fin prep.indents.size} {prior : List Event} {ch : Char}
    (original : PairedMapSource start first before old prior)
    (step : scanNextToken_preprocess before = .ok (some (prep,ch)))
    (row : prep.indents[level] = before.indents[old]) : PairedMapSource start first prep level prior :=
  original.reindex row (fun _ mark _ =>
    (L4YAML.Proofs.RegisterWitness.preprocess_markedCols step
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before)).mem mark)

/-- A fresh key at this real source row cannot push a replacement mapping.
    The column bound is produced from the actual row and scanner monotonicity. -/
lemma fresh_colon_source_row {start first : SurfPos} {before after : ScannerState}
    {old : Fin before.indents.size} (source : MapSource start first before old)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before) (step : scanValue before = .ok after)
    (live : (scanValueClearKey before).simpleKey.possible = true)
    (fresh : before.simpleKey.pos = before.currentPos)
    (column : width before old = before.col) : after.indents = before.indents := by
  have top := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last base.size_pos
  have last : before.indents.size-1 < before.indents.size := by have := base.size_pos; omega
  have lower := mono.le_last (before.indents.size-1) last old.val old.isLt (by omega)
  have positive := source.nonnegative
  have rowCol : before.indents[old].column = (before.col : Int) := by
    change before.indents[old].column.toNat = before.col at column
    omega
  have bound : (before.col : Int) ≤ before.currentIndent := by rw [top,←rowCol]; exact lower
  exact fresh_colon_indents step live fresh bound

/-- Fresh empty-key routing consumes the original S/T context and both
    completed histories. It PRODUCES the actual T value park and preserves
    the SAME original mapping at the current after row. -/
lemma PairedMapSource.fresh_colon {start first colon block : SurfPos} {before after : ScannerState}
    {old : Fin before.indents.size} {prior past closed openEvents : List Event}
    (original : PairedMapSource start first before old prior)
    (historyS : MapPrefix before old first colon)
    (historyT : TMapPrefix (width before old) first colon past)
    (state : DocBridge.TSLYamlStream start before block closed openEvents [])
    (coupled : closed ++ openEvents = prior ++ past)
    (corr : ScannerSurfCorr before colon) (peek : before.peek? = some ':')
    (dispatch : scanNextToken_dispatchBlockIndicators before ':' = .ok (some after))
    (placeholders : L4YAML.Proofs.ScannerPlainScalarValid.AllKeysPlaceholderInv before)
    (slots : L4YAML.Proofs.PendingKeySound.SlotsOk before)
    (base : L4YAML.Proofs.IndentStackBase.SentinelBase before)
    (mono : L4YAML.Proofs.IndentStackMono.Mono before)
    (live : (scanValueClearKey before).simpleKey.possible = true)
    (fresh : before.simpleKey.pos = before.currentPos)
    (column : width before old = before.col)
    (floor : L4YAML.Proofs.PreprocessIndentStable.IndentFloor after (width before old+1))
    (next : NextIsSep after) :
    ∃ (level : Fin after.indents.size) (value : SurfPos), level.val = old.val ∧
      GLit ':' colon value ∧ ScannerSurfCorr after value ∧
      DocBridge.TSLYamlStream start after block closed openEvents [] ∧
      TPendingNode start after false block value closed openEvents [] ∧
      PairedMapSource start first after level prior ∧
      PairedMapSource start colon after level (prior ++ past) := by
  have raw := dispatchBlock_colon_scanValue dispatch
  have arrays := fresh_colon_source_row original.surface base mono raw live fresh column
  let level : Fin after.indents.size := ⟨old.val,by rw [arrays]; exact old.isLt⟩
  have row : after.indents[level] = before.indents[old] := by simp only [arrays]; rfl
  have cover : ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols after,
      column < width after level → column ∈ L4YAML.Proofs.RegisterWitness.markedCols before :=
    fun _ member _ => (L4YAML.Proofs.RegisterWitness.scanValue_markedCols raw
      (L4YAML.Proofs.RegisterWitness.MarkedColsIn.self before) slots).mem member
  obtain ⟨value,token,atValue,afterState,park⟩ := empty_colon_step_from_history
    state corr peek dispatch placeholders original.trace historyT coupled floor next
  exact ⟨level,value,rfl,token,atValue,afterState,park,
    original.reindex row cover,(original.after_history historyS historyT).reindex row cover⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
