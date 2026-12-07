import SequenceLeafSource
import RebuiltOwnerTransport
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.OwnerSource
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.CouplingBridge
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.OwnerSource

/-- Produce every original owner from the actual completed sequence
    source and item; do not assume an owner at the return boundary. -/
lemma CompletedSequenceProduced.original_owners {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : CompletedSequenceProduced start prior sc) (bundle : ScanBundle sc) :
    ∃ gram scan, ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
      ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, Owner start gram sc column := by
  obtain ⟨slot,level,_,gram,scan,_,_,top,source,corr,whites,itemS,_⟩ := phase.active
  refine ⟨gram,scan,corr,whites,source.surface.owners (marked_le_top_row bundle.mono top) ?_⟩
  intro ending comments
  exact ⟨ending,itemS ending comments,.nil _ _⟩

/-- The own value line is available at EACH actual marked column, rather
    than requiring one selected owner above every remaining mark. -/
lemma Owner.own_value_line {start gram : SurfPos} {sc : ScannerState} {column : Nat}
    (owner : Owner start gram sc column) :
    ∀ line, SSLComments gram line → ExplValueLine start column line := by
  obtain ⟨question,slot,token,key,complete,_⟩ := owner
  intro line comments ind value indentation colon ending node
  exact ResumeFrames.one (complete ending
    (.explicit _ _ _ _ _ _ _ token (key line comments) indentation colon node))

lemma CompletedSequenceProduced.all_value_lines {start : SurfPos} {prior : List Event} {sc : ScannerState}
    (phase : CompletedSequenceProduced start prior sc) (bundle : ScanBundle sc) :
    ∃ gram scan, ScannerSurfCorr sc scan ∧ GStar SSWhite gram scan ∧
      ∀ column ∈ L4YAML.Proofs.RegisterWitness.markedCols sc,
        ∀ line, SSLComments gram line → ExplValueLine start column line := by
  obtain ⟨gram,scan,corr,whites,owners⟩ := phase.original_owners bundle
  exact ⟨gram,scan,corr,whites,fun column marked => (owners column marked).own_value_line⟩

end L4YAML.Proofs.Serialization.TraceOf.OwnerSource
