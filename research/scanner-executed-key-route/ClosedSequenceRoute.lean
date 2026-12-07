module
public import InlineKeyRoute
public import AlignedFlow
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.CouplingBridge
lemma flow_content_as_sequence {n : Nat} {c : YamlContext} {base inside ending : SurfPos}
    {events : List Event} (content : TFlowContent n c base ending events)
    (left : GLit '[' base inside) : TFlowSequence n c base ending events := by
  cases content with
  | plain _ _ _ _ plain => exact (plain_not_lit plain left (by decide) (by decide)).elim
  | flowSeq _ _ _ _ _ sequence => exact sequence
  | flowMap _ _ _ _ _ mapping =>
    obtain ⟨_,right⟩ := map_lit mapping
    cases left
    cases right
  | singleQ _ _ _ _ quoted =>
    obtain ⟨_,right⟩ := sq_lit quoted
    cases left
    cases right
  | doubleQ _ _ _ _ quoted =>
    obtain ⟨_,right⟩ := dq_lit quoted
    cases left
    cases right

/-- The real future close's produced content and following actual colon
    give the old FlowRoute. A completed future key is not supplied. -/
lemma ClosedFlowAt.inline_sequence_route {start base inside colon value : SurfPos}
    {prior : List Event} {sc : L4YAML.Scanner.ScannerState} {m : Nat}
    (closed : ClosedFlowAt base prior sc) (corr : ScannerSurfCorr sc colon)
    (left : GLit '[' base inside) (delimiter : GLit ':' colon value)
    (nonzero : colon.col ≠ 0)
    (bound : m ≤ L4YAML.Proofs.PreprocessIndentStable.minContentIndentOf sc) :
    FlowRoute start base m prior := by
  obtain ⟨ending,events,atEnd,content,coupling⟩ := closed
  have same : ending = colon := ScannerSurfCorr_unique atEnd corr
  subst ending
  exact .of_inline_sequence_key (flow_content_as_sequence (content m bound) left) delimiter nonzero
end L4YAML.Proofs.Serialization.TraceOf.StreamBridge
end
