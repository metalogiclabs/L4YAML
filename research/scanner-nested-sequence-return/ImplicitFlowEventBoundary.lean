import OriginalSequenceImplicitRead
import ImplicitFlowEventControl
import UpstreamVerdictRefutation
import Lean
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The implicit scalar phase's assurance prefix is an actual current
scanner projection. Its original open key hole precedes the silent read. -/
lemma OriginalSequenceImplicitRead.current_events {start rootSlot : SurfPos} {prior events : List Event}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceImplicitRead start prior events sc root rootSlot) :
    goOut sc.tokens.toList []=(prior++events,[]) := by
  obtain ⟨_,_,_,closed,opened,_,_,state,_,coupled,_,_⟩ := current.completed.route
  simpa only [coupled] using state.events

/-- Nonempty actual key events cannot be erased when thawing into the
existing SILENT scalar phase. This rejects reusing it with the old prefix. -/
lemma OriginalSequenceImplicitRead.cannot_erase_events {start rootSlot : SurfPos}
    {sc : ScannerState} {root : Fin sc.indents.size}
    (observed : goOut sc.tokens.toList []≠([],[])) :
    ¬ OriginalSequenceImplicitRead start [] [] sc root rootSlot := by
  intro current
  exact observed (by simpa only [List.append_nil] using current.current_events)
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource

namespace ImplicitFlowEventBoundary
def input := implicitFlowInput false false "[&a a]"
def seed := scanSeed input
def stage : Nat → ScannerState
  | 0 => seed
  | k+1 => (scanNextToken (stage k)).toOption.join.getD seed
lemma observed : goOut (stage 6).tokens.toList []=([.defineAnchor "a"],[]) ∧
    (stage 6).flowLevel=0 ∧ (stage 6).simpleKey.possible=true := by native_decide
lemma erased_phase_refuted (start slot : SurfPos) (root : Fin (stage 6).indents.size) :
    ¬ OriginalSequenceImplicitRead start [] [] (stage 6) root slot := by
  apply OriginalSequenceImplicitRead.cannot_erase_events
  rw [observed.1]
  simp
end ImplicitFlowEventBoundary

run_cmd Lean.Elab.Command.liftCoreM do
  let standard := #[``propext,``Classical.choice,``Quot.sound]
  for root in #[``OriginalSequenceImplicitRead.current_events,``OriginalSequenceImplicitRead.cannot_erase_events,
      ``ImplicitFlowEventBoundary.erased_phase_refuted] do
    let axioms ← Lean.collectAxioms root
    if axioms.contains ``sorryAx then throwError "sorryAx in flow prefix negative boundary"
    let mut replay : Nat := 0
    for claim in axioms do
      unless standard.contains claim do
        unless (← L4YAML.replayBooleanAxiom claim) do throwError "Flow event counterexample replay failed:{claim}"
        replay := replay+1
    if root != ``ImplicitFlowEventBoundary.erased_phase_refuted then
      unless axioms.all standard.contains do throwError "Prefix projection/refutation changed standard profile"
    Lean.logInfo m!"Flow-event boundary PASS:{root};raw={axioms.size};replay={replay}/{replay}"
  Lean.logInfo "Actual anchored flow key adds a nonempty event delta while preserving original rows/marks;old zero-event scalar phase is machine-refuted on its real close."
  Lean.logInfo "Flow extension must retain before-key prefix AND newly read key events;no erasure,duplication or new semantic assumption."
  Lean.logInfo "This is a negative boundary/local candidate;positive original flow cycle and all-phase B/BF remain OPEN."
