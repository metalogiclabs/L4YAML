import ActualImplicitScalarColon
import FrozenOriginalFlow
import RuntimeLineReadBridge
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.CursorSpan L4YAML.Proofs.ScanStrictCoupling L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.TabIndentBridge L4YAML.Proofs.PreprocessIndentStable
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- The actual first-close path and successful saved-key colon produce
an implicit key WITH its exact event delta. Inline syntax, no-break,
original-key line identity and after cursors are conclusions. The close
back-character is a physical observation, not a supplied grammar witness.
This consumes the existing FlowMotion producer; it does not assert total
production of the original outer continuation. -/
lemma FlowMotion.actual_implicit_key {start first : SurfPos} {prior : List Event}
    {atOpen opened closed prep after : ScannerState} {ch : Char}
    (motion : FlowMotion start first prior opened)
    (dispatch : scanNextToken_dispatchFlowIndicators atOpen ch=.ok (some opened))
    (atFirst : ScannerSurfCorr atOpen first)
    (zero : atOpen.flowLevel=0) (sync : L4YAML.Proofs.FlowSync.FlowSync atOpen)
    (openedSync : L4YAML.Proofs.FlowSync.FlowSync opened) (positive : 1≤opened.flowLevel)
    (fresh : atOpen.simpleKey.pos=atOpen.currentPos)
    (path : FlowClosePath opened closed)
    (back : closed.peekBack?=some ']' ∨ closed.peekBack?=some '}')
    (walk : scanNextToken_preprocess closed=.ok (some (prep,':')))
    (colonDispatch : scanNextToken_dispatchBlockIndicators prep ':'=.ok (some after)) (block : prep.inFlow=false)
    (live : (scanValueClearKey prep).simpleKey.possible=true)
    (nonempty : prep.simpleKey.pos.offset<prep.offset) :
    ∃ colon value keyEvents, ScannerSurfCorr prep colon ∧ GLit ':' colon value ∧
      ScannerSurfCorr after value ∧ TImplicitKey first colon keyEvents ∧
      goOut closed.tokens.toList []=(prior++keyEvents,[]) := by
  obtain ⟨ending,keyEvents,atEnd,content,coupled⟩ := (motion.close_path positive path).2
  obtain ⟨colon,atColon⟩ := scanNextToken_preprocess_corr closed ending atEnd prep ':' walk
  have peek := preprocess_some_peek walk
  have step := dispatchBlock_colon_scanValue colonDispatch
  obtain ⟨value,token,atValue⟩ := dispatchBlockValue_full_prod prep colon atColon peek colonDispatch
  have identity := L4YAML.Proofs.SavedFramePath.original_key_after_path zero sync dispatch openedSync
    positive motion.noDirectives path walk nonempty
  have fields := L4YAML.Proofs.ColFloor.scanValueClearKey_fields prep
  have validation := L4YAML.Proofs.ColFloor.scanValueValidate_key_line
    (scanValue_validation_of_success step) (fields.2.2.2.2.1.trans block) live
  have sameLine : atOpen.line=prep.line := by
    rw [L4YAML.Proofs.KeySnapshot.surviving_clear_identity prep live,identity,fresh] at validation
    exact validation.trans fields.1
  have moved := ((dispatchFlow_motion dispatch).trans (motion.source_motion positive path)).trans (preprocess_motion walk)
  have unbroken := moved.noBreak atFirst atColon sameLine
  have gate : ending=ending → closed.col≠0 →
      ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk closed ∧ closed.peek?=some '#') := by
    intro _
    rcases back with left | right
    · exact park_gate_of_peekBack left (by decide)
    · exact park_gate_of_peekBack right (by decide)
  have inline := content_inline_colon (content 0 (Nat.zero_le _)) (.nil _) atEnd gate walk atColon token unbroken
  have converted := KeyConversion.trace_flowContent_toKey (content 0 (Nat.zero_le _)) (Or.inl ⟨rfl,rfl⟩)
  have keyContent : TFlowContent 0 .blockKey first ending keyEvents := by
    rcases converted with key | residue
    · exact key
    · have suffix := gopt_suffix (fun _ _ => sSeparateInLine_suffix) inline
      rcases residue with broken | eof
      · exact (unbroken (L4YAML.Proofs.SurfaceSpan.breakBetween_extend_right suffix broken)).elim
      · have empty : colon.chars=[] := by
          unfold L4YAML.Surface.atEnd at eof
          rw [eof] at suffix
          exact List.eq_nil_of_suffix_nil suffix
        cases token
        cases empty
  exact ⟨colon,value,keyEvents,atColon,token,atValue,
    .jsonKey _ _ _ _ (.content _ _ _ _ _ keyContent) inline,coupled⟩
end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
