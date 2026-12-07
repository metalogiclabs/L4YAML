import UnderRunOrigin
import RightOpeningMetadata
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
set_option autoImplicit false
namespace OpeningKeyOrigin
abbrev dispatchState (s : ScannerState) : ScannerState :=
  if s.allowDirectives then {s with allowDirectives := false,documentEverStarted := true} else s

/-- The actual under-run opening produces the saved-line premise consumed
    by the original-frame theorem. The original versus empty-key role is
    still selected by the actual colon's earlier-key offset. -/
lemma original_key_of_actual_under_run {start base ending colon value : SurfPos}
    {prior : List Event} {sc openingPrep opened closed prep after : ScannerState} {ch : Char}
    (depth : Depth0 start sc) (fullStep : scanNextToken sc = .ok (some opened))
    (zero : sc.flowLevel = 0) (positive : 1 ≤ opened.flowLevel)
    (openingWalk : scanNextToken_preprocess sc = .ok (some (openingPrep,ch)))
    (under : OpenUnderRun start sc openingPrep ch)
    (motion : FlowMotion start base prior opened) (path : FlowClosePath opened closed)
    (walk : scanNextToken_preprocess closed = .ok (some (prep,':')))
    (first : ScannerSurfCorr openingPrep base) (last : ScannerSurfCorr closed ending)
    (prepared : ScannerSurfCorr prep colon) (colonStep : scanValue prep = .ok after)
    (block : prep.inFlow = false) (possible : (scanValueClearKey prep).simpleKey.possible = true)
    (sync : L4YAML.Proofs.FlowSync.FlowSync (dispatchState openingPrep))
    (openedSync : L4YAML.Proofs.FlowSync.FlowSync opened)
    (nonempty : prep.simpleKey.pos.offset < prep.offset)
    (inline : GOpt SSeparateInLine ending colon) (delimiter : GLit ':' colon value) :
    ∃ events, TImplicitKey base colon events ∧
      L4YAML.Proofs.Serialization.TokenEvents.goOut closed.tokens.toList [] = (prior ++ events,[]) := by
  have origin := actual_under_run_origin depth fullStep zero positive openingWalk under
  have dispatch := L4YAML.Proofs.Serialization.TraceOf.OwnerSource.flow_open_dispatch_of_next
    fullStep zero positive openingWalk
  have openingZero : (dispatchState openingPrep).flowLevel = 0 := by
    dsimp only [dispatchState]
    rw [allowDirectives_update_flowLevel,preprocess_preserves_flowLevel sc openingPrep ch openingWalk,zero]
  have keyLine : (dispatchState openingPrep).simpleKey.pos.line = (dispatchState openingPrep).line := by
    dsimp only [dispatchState]
    rw [allowDirectives_update_simpleKey,allowDirectives_update_line,origin.2]
    rfl
  exact motion.implicit_key_of_original_frame dispatch positive path walk
    (corr_of_allowDirectives_update first) last prepared colonStep block possible openingZero sync
    openedSync keyLine nonempty inline delimiter
end OpeningKeyOrigin
