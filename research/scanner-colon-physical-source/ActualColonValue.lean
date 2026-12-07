import ColonPhysicalSource
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- The actual marked later-line colon AND actual proper value reader
    PRODUCE original after-value ownership. Physical row/consumed-mark
    facts are produced internally; neither is a caller premise.
    Feeds scanner trace converse and the strict R2 value-line consumers. -/
lemma CompletedTraceOrigins.actual_colon_value {start : SurfPos} {prior : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    {before prep middle leafPrep after : ScannerState} {ch : Char}
    (phase : CompletedTraceOrigins start prior before) (bundle : ScanBundle before)
    (colonWalk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (colonBlock : prep.inFlow = false)
    (colonRaw : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      ':' = .ok (some middle))
    (colonStep : scanNextToken before = .ok (some middle))
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (marked : prep.col ∈ L4YAML.Proofs.RegisterWitness.markedCols prep)
    (leafWalk : scanNextToken_preprocess middle = .ok (some (leafPrep,ch)))
    (leafBlock : leafPrep.inFlow = false)
    (notDoc : (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep).col = 0 →
      atDocumentBoundary (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (content : scanNextToken_dispatchContent
      (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep)
      ch = .ok after)
    (right : middle.col ≤ leafPrep.col) : CompletedValueTraceOrigins start prior after := by
  have parked := phase.actual_landed_colon bundle colonWalk colonBlock colonRaw next nic real later nonzero marked
  obtain ⟨gram,scan,corr,whites,_⟩ := phase.original_owners bundle
  have physical := actual_marked_colon_physical bundle corr whites next nic real later nonzero colonWalk colonBlock colonRaw marked
  exact parked.actual_leaf (bundle.step colonStep) leafWalk leafBlock notDoc amp alias tag literal folded content right
    physical.1 physical.2

/-- The actual marked later-line colon AND actual proper value reader
    PRODUCE original after-value ownership. Physical row/consumed-mark
    facts are produced internally; neither is a caller premise.
    Feeds scanner trace converse and the strict R2 value-line consumers. -/
lemma CompletedValueTraceOrigins.actual_colon_value {start : SurfPos} {prior : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    {before prep middle leafPrep after : ScannerState} {ch : Char}
    (phase : CompletedValueTraceOrigins start prior before) (bundle : ScanBundle before)
    (colonWalk : scanNextToken_preprocess before = .ok (some (prep,':')))
    (colonBlock : prep.inFlow = false)
    (colonRaw : scanNextToken_dispatchBlockIndicators
      (if prep.allowDirectives then {prep with allowDirectives := false,documentEverStarted := true} else prep)
      ':' = .ok (some middle))
    (colonStep : scanNextToken before = .ok (some middle))
    (next : NextIsSep before) (nic : before.needIndentCheck = false)
    (real : LastTokenReal before.tokens) (later : before.line < prep.line) (nonzero : before.col ≠ 0)
    (marked : prep.col ∈ L4YAML.Proofs.RegisterWitness.markedCols prep)
    (leafWalk : scanNextToken_preprocess middle = .ok (some (leafPrep,ch)))
    (leafBlock : leafPrep.inFlow = false)
    (notDoc : (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep).col = 0 →
      atDocumentBoundary (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep) = false)
    (amp : ch ≠ '&') (alias : ch ≠ '*') (tag : ch ≠ '!') (literal : ch ≠ '|') (folded : ch ≠ '>')
    (content : scanNextToken_dispatchContent
      (if leafPrep.allowDirectives then {leafPrep with allowDirectives := false,documentEverStarted := true} else leafPrep)
      ch = .ok after)
    (right : middle.col ≤ leafPrep.col) : CompletedValueTraceOrigins start prior after := by
  have parked := phase.actual_landed_colon bundle colonWalk colonBlock colonRaw next nic real later nonzero marked
  obtain ⟨gram,scan,_,corr,whites,_⟩ := phase.active
  have physical := actual_marked_colon_physical bundle corr whites next nic real later nonzero colonWalk colonBlock colonRaw marked
  exact parked.actual_leaf (bundle.step colonStep) leafWalk leafBlock notDoc amp alias tag literal folded content right
    physical.1 physical.2

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
