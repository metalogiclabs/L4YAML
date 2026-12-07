import ActualOriginalFlowValuePark
import ActualFlowCloseBack
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScanStrictCoupling
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge
/-- Stack synchrony is produced at the actual seed and already has an
unconditional next-token preservation theorem. It is a current state
projection,not a semantic after-owner or copied history. -/
lemma scanSeed_flowSync (input : String) : L4YAML.Proofs.FlowSync.FlowSync (scanSeed input) := by
  have emitted := L4YAML.Proofs.FlowSync.FlowSync.emit (ScannerState.mk' input) .streamStart
    (L4YAML.Proofs.FlowSync.FlowSync_mk' input)
  unfold scanSeed
  split
  · exact L4YAML.Proofs.FlowSync.FlowSync.consumeBOM _ emitted
  · exact emitted
end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource
/-- The original operational live value producer derives BOTH opening
stack synchronies from one current physical invariant and derives the
closing character from the actual first-close path. All original source,
open routes,key events and live colon/value production remain internal.
Capstone chain:current original ownership→R2 packets→B/BF→scan trace. -/
lemma OriginalSequencePending.actual_flow_value_from_path {start rootSlot : SurfPos} {prior events : List Event}
    {before openPrep opened read prep after : ScannerState} {root : Fin before.indents.size} {ch : Char}
    (current : OriginalSequencePending start prior events before root rootSlot)
    (surface : SDepth0 start before) (bundle : ScanBundle before) (zero : before.flowLevel=0)
    (openingWalk : scanNextToken_preprocess before=.ok (some (openPrep,ch)))
    (openingDispatch : scanNextToken_dispatchFlowIndicators (FlowKeyActive openPrep) ch=.ok (some opened))
    (openingStep : scanNextToken before=.ok (some opened)) (positive : 1≤opened.flowLevel)
    (proper : before.currentIndent<(openPrep.col:Int))
    (fresh : openPrep.simpleKey.pos=openPrep.currentPos)
    (beforeSync : L4YAML.Proofs.FlowSync.FlowSync before)
    (flowPath : FlowClosePath opened read)
    (walk : scanNextToken_preprocess read=.ok (some (prep,':'))) (block : prep.inFlow=false)
    (dispatch : scanNextToken_dispatchBlockIndicators prep ':'=.ok (some after))
    (actual : scanNextToken read=.ok (some after))
    (live : (scanValueClearKey prep).simpleKey.possible=true)
    (nonempty : prep.simpleKey.pos.offset<prep.offset) :
    ∃ (keyEvents : List Event) (returned : Fin after.indents.size),returned.val=root.val ∧
      goOut read.tokens.toList []=((prior++events)++keyEvents,[]) ∧
      OriginalSequenceImplicitValue start prior events after returned rootSlot keyEvents := by
  have syncPrep := L4YAML.Proofs.FlowSync.FlowSync_preprocess before openPrep ch openingWalk beforeSync
  have sync : L4YAML.Proofs.FlowSync.FlowSync (FlowKeyActive openPrep) := by
    unfold FlowKeyActive
    split <;> exact syncPrep
  have openedSync := L4YAML.Proofs.FlowSync.FlowSync_scanNextToken before opened beforeSync openingStep
  have closing : read.peekBack?=some ']' ∨ read.peekBack?=some '}' := by
    obtain ⟨slot,_,_,_,corr,_,_⟩ := current.original_source bundle
    obtain ⟨openedCursor,openedCorr⟩ := scanNextToken_corr before slot corr opened openingStep
    exact flowPath.closing_back positive openedCorr
  exact current.actual_flow_value_park surface bundle zero openingWalk openingDispatch openingStep positive proper
    fresh sync openedSync flowPath closing walk block dispatch actual live nonempty
end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
