import OriginalImplicitValue
import OriginalSequenceMapReturn
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The live implicit value has a pre-key original source prefix and a
separate, already consumed key-event delta. Both are explicit indices;
the actual current scanner contains their concatenation. -/
lemma OriginalSequenceImplicitValue.current_events {start rootSlot : SurfPos}
    {prior events keyEvents : List Event} {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceImplicitValue start prior events sc root rootSlot keyEvents) :
    goOut sc.tokens.toList []=(prior++events++keyEvents,[]) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,state,_,coupled,_,_⟩ := current.focus
  simpa only [coupled] using state.events

/-- A nonempty actual key delta cannot be reinterpreted as the old silent
value phase at the same scanner, original root and pre-key prefix. -/
lemma OriginalSequenceImplicitValue.cannot_erase_key_events {start rootSlot : SurfPos}
    {prior events keyEvents : List Event} {sc : ScannerState} {root : Fin sc.indents.size}
    (current : OriginalSequenceImplicitValue start prior events sc root rootSlot keyEvents)
    (nonempty : keyEvents≠[]) :
    ¬ OriginalSequenceImplicitValue start prior events sc root rootSlot := by
  intro erased
  have same := congrArg Prod.fst (current.current_events.symm.trans erased.current_events)
  have lengths := congrArg List.length same
  simp only [List.length_append,List.length_nil] at lengths
  have zero : keyEvents.length=0 := by omega
  exact nonempty (List.length_eq_zero_iff.mp zero)

/-- The ACTUAL value reader and real dedented dash preserve the SAME
original root/slot, paired sources, recursive ownership and BOTH open
routes, while carrying key events exactly once into the returned phase.
The input is the existing live implicit-value invariant generalized by
its explicit key delta; no after owner/source/route is a caller premise. -/
lemma OriginalSequenceImplicitValue.actual_value_return_with_key_events
    {start rootSlot : SurfPos} {prior events keyEvents : List Event}
    {before valuePrep valued dashPrep after : ScannerState}
    {root : Fin before.indents.size} {landing : Fin valued.indents.size} {ch : Char}
    (current : OriginalSequenceImplicitValue start prior events before root rootSlot keyEvents)
    (bundle : ScanBundle before)
    (valueWalk : scanNextToken_preprocess before=.ok (some (valuePrep,ch))) (valueBlock : valuePrep.inFlow=false)
    (amp : ch≠'&') (alias : ch≠'*') (tag : ch≠'!') (literal : ch≠'|') (folded : ch≠'>')
    (valueRaw : scanNextToken_dispatchContent
      (if valuePrep.allowDirectives then {valuePrep with allowDirectives:=false,documentEverStarted:=true} else valuePrep) ch=.ok valued)
    (valueProper : before.currentIndent<(valuePrep.col:Int))
    (valueStep : scanNextToken before=.ok (some valued))
    (dashWalk : scanNextToken_preprocess valued=.ok (some (dashPrep,'-'))) (dashBlock : dashPrep.inFlow=false)
    (dashRaw : scanNextToken_dispatchBlockIndicators
      (if dashPrep.allowDirectives then {dashPrep with allowDirectives:=false,documentEverStarted:=true} else dashPrep) '-'=.ok (some after))
    (next : NextIsSep valued) (nic : valued.needIndentCheck=false) (real : LastTokenReal valued.tokens)
    (later : valued.line<dashPrep.line) (nonzero : valued.col≠0)
    (above : root.val≤landing.val) (below : landing.val<valued.indents.size-1)
    (column : valued.indents[landing].column=(dashPrep.col:Int)) :
    ∃ returned : Fin after.indents.size,returned.val=root.val ∧
      OriginalSequencePending start prior (events++keyEvents) after returned rootSlot := by
  obtain ⟨valueRoot,same,completed⟩ := current.actual_leaf_with_key_events bundle valueWalk valueBlock
    amp alias tag literal folded valueRaw valueProper
  obtain ⟨returned,returnedSame,pending⟩ := completed.actual_dash (bundle.step valueStep) dashWalk dashBlock dashRaw
    next nic real later nonzero (by omega) below column
  exact ⟨returned,returnedSame.trans same,pending⟩
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
