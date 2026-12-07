import EventfulFlowImplicitKey
import ImplicitSavedKeyOpening
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.CursorSpan L4YAML.Proofs.TabIndentBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
lemma FlowClosePath.scan_bundle {before after : ScannerState}
    (path : FlowClosePath before after) (bundle : ScanBundle before) : ScanBundle after := by
  induction path with
  | close step _ => exact bundle.step step
  | step step _ rest ih => exact ih (bundle.step step)
end L4YAML.Proofs.Serialization.TraceOf
namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge
/-- The real saved outer frame and actual source motion identify the key
at the later colon. The transient cursor is derived from CURRENT saved
coordinates; no historical scanner is stored in any carrier. -/
lemma FlowMotion.original_key_cursor {start first colon : SurfPos} {prior : List Event}
    {atOpen opened read prep : ScannerState} {ch : Char}
    (motion : FlowMotion start first prior opened)
    (dispatch : scanNextToken_dispatchFlowIndicators atOpen ch=.ok (some opened))
    (atFirst : ScannerSurfCorr atOpen first)
    (zero : atOpen.flowLevel=0) (sync : L4YAML.Proofs.FlowSync.FlowSync atOpen)
    (openedSync : L4YAML.Proofs.FlowSync.FlowSync opened) (positive : 1≤opened.flowLevel)
    (fresh : atOpen.simpleKey.pos=atOpen.currentPos) (path : FlowClosePath opened read)
    (walk : scanNextToken_preprocess read=.ok (some (prep,':')))
    (prepared : ScannerSurfCorr prep colon) (nonempty : prep.simpleKey.pos.offset<prep.offset) :
    ScannerSurfCorr {prep with offset:=prep.simpleKey.pos.offset,col:=prep.simpleKey.pos.col} first := by
  have identity:=L4YAML.Proofs.SavedFramePath.original_key_after_path zero sync dispatch openedSync
    positive motion.noDirectives path walk nonempty
  have moved:=((dispatchFlow_motion dispatch).trans (motion.source_motion positive path)).trans (preprocess_motion walk)
  refine ⟨?_,?_,prepared.end_eq,?_,prepared.indent_cols_nonneg⟩
  · change CharsFromOffset prep.input prep.simpleKey.pos.offset first.chars
    rw [identity,fresh,← moved.1]
    exact atFirst.chars_from
  · change first.col=prep.simpleKey.pos.col
    rw [identity,fresh]
    exact atFirst.col_eq
  · change ∃ leading,prep.input.toList=leading++first.chars ∧ listByteSize leading=prep.simpleKey.pos.offset
    rw [identity,fresh,← moved.1]
    exact atFirst.input_prefix

/-- Successful actual colon validation supplies the original flow key's
leading-space geometry, irrespective of its nonempty assurance events. -/
lemma FlowMotion.original_key_spaces {start first colon : SurfPos} {prior : List Event}
    {atOpen opened read prep after : ScannerState} {ch : Char}
    (motion : FlowMotion start first prior opened)
    (dispatch : scanNextToken_dispatchFlowIndicators atOpen ch=.ok (some opened))
    (atFirst : ScannerSurfCorr atOpen first)
    (zero : atOpen.flowLevel=0) (sync : L4YAML.Proofs.FlowSync.FlowSync atOpen)
    (openedSync : L4YAML.Proofs.FlowSync.FlowSync opened) (positive : 1≤opened.flowLevel)
    (fresh : atOpen.simpleKey.pos=atOpen.currentPos) (path : FlowClosePath opened read)
    (walk : scanNextToken_preprocess read=.ok (some (prep,':')))
    (prepared : ScannerSurfCorr prep colon)
    (colonDispatch : scanNextToken_dispatchBlockIndicators prep ':'=.ok (some after)) (block : prep.inFlow=false)
    (live : (scanValueClearKey prep).simpleKey.possible=true) (nonempty : prep.simpleKey.pos.offset<prep.offset) :
    ∀ leading,leading.chars <:+ atOpen.input.toList →
      ¬ (∃ a b,GStar SSWhite leading a ∧ SSWhite a b ∧ a.chars.head?=some '\t' ∧ GStar SSWhite b first) := by
  have atKey:=motion.original_key_cursor dispatch atFirst zero sync openedSync positive fresh path walk prepared nonempty
  have moved:=((dispatchFlow_motion dispatch).trans (motion.source_motion positive path)).trans (preprocess_motion walk)
  have noTabs:=scanValue_live_saved_key_no_tab block live (dispatchBlock_colon_scanValue colonDispatch)
  intro leading located tab
  have locatedNow : leading.chars <:+ prep.input.toList := by rw [← moved.1]; exact located
  have found:=tabRun_scan_of_located atKey locatedNow tab
  change ScannerState.hasTabInPrecedingWhitespaceLoop prep.input prep.simpleKey.pos.offset prep.simpleKey.pos.offset=true at found
  rw [noTabs] at found
  cases found
end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
