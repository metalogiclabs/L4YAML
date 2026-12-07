import ActualColonLanding
import CompletedTraceOrigins
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Actual landed colon selects its ORIGINAL owner from the completed phase.
The value remains a future grammar operand; actual value production is not
claimed by this consumer. Feeds scan_content_gives_stream_v2 / trace converse. -/
lemma CompletedTraceOrigins.actual_colon_return {start : SurfPos} {prior : List Event}
    {before prep after : ScannerState}
    (phase : CompletedTraceOrigins start prior before) (bundle : ScanBundle before)
    (next : NextIsSep before)
    (walk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (block : prep.inFlow = false)
    (dispatch : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      ':' = .ok (some after))
    (unchecked : before.needIndentCheck = false) (real : L4YAML.Proofs.FlowAdjacency.LastTokenReal before.tokens)
    (crossed : prep.line ≠ before.line)
    (selected : prep.col ∈ L4YAML.Proofs.RegisterWitness.markedCols before) :
    ∃ gram scan line colon value,
      ScannerSurfCorr before scan ∧ ScannerSurfCorr prep colon ∧
      SSLComments gram line ∧ SIndent prep.col line colon ∧ GLit ':' colon value ∧
      ∀ ending events, TBlockIndented prep.col .blockOut value ending events →
        TResumeFrames (TLYamlStream start) [L4YAML.Proofs.IndentStackCover.FrameLevel.map prep.col]
          ending (prior ++ events) := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := phase.original_owners bundle
  obtain ⟨colon,prepared⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr before scan corr prep ':' walk
  obtain ⟨line,comments,zero,indent⟩ := actual_colon_landing corr whites next walk prepared block dispatch unchecked real crossed
  have columns : colon.col = prep.col := prepared.col_eq
  have indentation : SIndent prep.col line colon := columns ▸ indent
  have peek := preprocess_some_peek walk
  have more : prep.offset < prep.inputEnd := by
    unfold ScannerState.peek? at peek
    split at peek
    · assumption
    · cases peek
  obtain ⟨ch,rest,eq,peek'⟩ := peek_corr prep colon prepared more
  rw [peek] at peek'
  cases peek'
  let value : SurfPos := ⟨rest,colon.col+1⟩
  have token : GLit ':' colon value := by
    cases colon with
    | mk chars col => simp only at eq; subst chars; exact .mk _ _
  exact ⟨gram,scan,line,colon,value,corr,prepared,comments,indentation,token,
    (owners prep.col selected).2.colon_return comments indentation token⟩

#print axioms CompletedTraceOrigins.actual_colon_return
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
