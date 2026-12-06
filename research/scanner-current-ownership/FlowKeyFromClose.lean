module
public import AlignedFlow
public import FlowSurfaceProjection
public import MapSource
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.StreamAccum

/-- The same actual content and assurance witness supplies both key
    grammars at the retained original slot. No completed-key premise is
    supplied, and neither annotation nor source identity is reconstructed
    from the later register. -/
lemma StreamBridge.ClosedFlowAt.key_source {base slot : SurfPos} {prior : List Event}
    {sc : ScannerState} {n : Nat}
    (closed : StreamBridge.ClosedFlowAt base prior sc)
    (separation : SSeparate (n+1) .flowOut slot base)
    (bound : n+1 ≤ minContentIndentOf sc) :
    ∃ ending events, ScannerSurfCorr sc ending ∧
      (∀ e, SSLComments ending e → SBlockIndented n .blockOut slot e) ∧
      (∀ e, SSLComments ending e → TBlockIndented n .blockOut slot e events) ∧
      goOut sc.tokens.toList [] = (prior ++ events,[]) := by
  obtain ⟨ending,events,corr,content,coupling⟩ := closed
  have node := content (n+1) bound
  exact ⟨ending,events,corr,
    (fun e comments => .node n .blockOut slot e (.flowInBlock (n+1) .blockOut slot base ending e
      separation (.content _ _ _ _ node.to_surface) comments)),
    (fun e comments => .node n .blockOut slot e events (.flowInBlock (n+1) .blockOut slot base ending e events
      separation (.content _ _ _ _ _ node) comments)),coupling⟩

/-- The actual closed content manufactures the original question's own
    owner and every proper-ancestor continuation from the retained whole
    mapping context/history. The key proofs remain at the named original
    slot alongside the owner; the after cursor and token events are real. -/
lemma OwnerSource.MapSource.owner_from_flow {start first question slot base : SurfPos}
    {prior : List Event} {sc : ScannerState} {level : Fin sc.indents.size}
    (source : OwnerSource.MapSource start first sc level)
    (history : OwnerSource.MapPrefix sc level first question)
    (token : GLit '?' question slot)
    (closed : StreamBridge.ClosedFlowAt base prior sc)
    (separation : SSeparate (OwnerSource.width sc level+1) .flowOut slot base)
    (bound : OwnerSource.width sc level+1 ≤ minContentIndentOf sc) :
    ∃ gram events, ScannerSurfCorr sc gram ∧
      (∀ e, SSLComments gram e → SBlockIndented (OwnerSource.width sc level) .blockOut slot e) ∧
      (∀ e, SSLComments gram e → TBlockIndented (OwnerSource.width sc level) .blockOut slot e events) ∧
      OwnerSource.Owner start gram sc (OwnerSource.width sc level) ∧
      goOut sc.tokens.toList [] = (prior ++ events,[]) := by
  obtain ⟨gram,events,corr,key,traceKey,coupling⟩ := closed.key_source separation bound
  refine ⟨gram,events,corr,key,traceKey,?_,coupling⟩
  exact ⟨question,slot,token,key,
    (fun v entry e tail => source.complete e (history.complete entry tail)),
    (fun older marked below v entry e tail =>
      source.resume e (history.complete entry tail) older marked below)⟩
end L4YAML.Proofs.Serialization.TraceOf
end
