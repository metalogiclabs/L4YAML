module
public import FlowStepMotion
public import AcceptedFlowClose
public import ClosedFlowImplicitKey
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CursorSpan L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed

lemma FlowMotion.noDirectives {start base : SurfPos} {prior : List Event} {sc : ScannerState}
    (motion : FlowMotion start base prior sc) : sc.allowDirectives = false := by
  obtain ⟨_,_,_,_,_,_,_,_,_,inside,_,_⟩ := motion
  exact inside.2.2

/-- All real token transitions from an opening to its first outer close
    produce source motion. Nested collections and every scalar/property
    arm are covered; no no-break or semantic key premise is supplied. -/
lemma FlowClosePath.source_motion {before after : ScannerState}
    (path : FlowClosePath before after) (positive : 1 ≤ before.flowLevel)
    (noDirectives : before.allowDirectives = false) : Motion before after := by
  induction path with
  | close step zero =>
    exact scanNextToken_motion_inFlow (by unfold ScannerState.inFlow; simp; omega) noDirectives step
  | step step nextPositive rest ih =>
    have first := scanNextToken_runtime_motion_inFlow
      (by unfold ScannerState.inFlow; simp; omega) noDirectives step
    exact first.1.trans (ih nextPositive first.2)

lemma FlowMotion.source_motion {start base : SurfPos} {prior : List Event} {before after : ScannerState}
    (motion : FlowMotion start base prior before) (positive : 1 ≤ before.flowLevel)
    (path : FlowClosePath before after) : Motion before after :=
  FlowClosePath.source_motion path positive motion.noDirectives

/-- The event-preserving implicit key is now derived from the execution
    path and the scanner's same-line coordinates, instead of a written
    no-break proof for one input. The actual outer key role must establish
    that coordinate equality; general accepted flow values need not. -/
lemma FlowMotion.implicit_key_of_source_path {start base ending colon value : SurfPos}
    {prior : List Event} {atOpen opened closed prep : ScannerState} {ch : Char}
    (dispatch : scanNextToken_dispatchFlowIndicators atOpen ch = .ok (some opened))
    (motion : FlowMotion start base prior opened) (positive : 1 ≤ opened.flowLevel)
    (path : FlowClosePath opened closed)
    (walk : scanNextToken_preprocess closed = .ok (some (prep,':')))
    (first : ScannerSurfCorr atOpen base) (last : ScannerSurfCorr closed ending)
    (prepared : ScannerSurfCorr prep colon) (sameLine : atOpen.line = prep.line)
    (inline : GOpt SSeparateInLine ending colon) (delimiter : GLit ':' colon value) :
    ∃ events, TImplicitKey base colon events ∧
      L4YAML.Proofs.Serialization.TokenEvents.goOut closed.tokens.toList [] = (prior ++ events,[]) := by
  have actualMotion := ((dispatchFlow_motion dispatch).trans (motion.source_motion positive path)).trans
    (preprocess_motion walk)
  have noBreak := actualMotion.noBreak first prepared sameLine
  exact (motion.close_path positive path).2.implicit_key_from_span last inline delimiter noBreak

lemma scanValue_validation_of_success {prep after : ScannerState}
    (run : scanValue prep = .ok after) : scanValueValidate (scanValueClearKey prep) = .ok () := by
  unfold scanValue at run
  simp only [bind,Except.bind] at run
  split at run
  · cases run
  · rename_i checkedUnit validated
    cases checkedUnit
    exact validated

/-- This variant consumes the real successful colon guard and saved-key
    coordinates. Same-line source evidence is a consequence of the guard,
    not a new semantic key/no-break assumption. -/
lemma FlowMotion.implicit_key_of_runtime_role {start base ending colon value : SurfPos}
    {prior : List Event} {atOpen opened closed prep after : ScannerState} {ch : Char}
    (dispatch : scanNextToken_dispatchFlowIndicators atOpen ch = .ok (some opened))
    (motion : FlowMotion start base prior opened) (positive : 1 ≤ opened.flowLevel)
    (path : FlowClosePath opened closed)
    (walk : scanNextToken_preprocess closed = .ok (some (prep,':')))
    (first : ScannerSurfCorr atOpen base) (last : ScannerSurfCorr closed ending)
    (prepared : ScannerSurfCorr prep colon) (colonStep : scanValue prep = .ok after)
    (block : prep.inFlow = false) (possible : (scanValueClearKey prep).simpleKey.possible = true)
    (originalLine : (scanValueClearKey prep).simpleKey.pos.line = atOpen.line)
    (inline : GOpt SSeparateInLine ending colon) (delimiter : GLit ':' colon value) :
    ∃ events, TImplicitKey base colon events ∧
      L4YAML.Proofs.Serialization.TokenEvents.goOut closed.tokens.toList [] = (prior ++ events,[]) := by
  have fields := L4YAML.Proofs.ColFloor.scanValueClearKey_fields prep
  have actualLine := L4YAML.Proofs.ColFloor.scanValueValidate_key_line
    (scanValue_validation_of_success colonStep) (fields.2.2.2.2.1.trans block) possible
  have sameLine : atOpen.line = prep.line := originalLine.symm.trans (actualLine.trans fields.1)
  exact motion.implicit_key_of_source_path dispatch positive path walk first last prepared sameLine inline delimiter

end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
end
