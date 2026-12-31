import Tests.Guards.Proofs.ParserShape.CompleteParserCensus

open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Tests.Guards
namespace RowQ

/-- Only scanner reachability is required. Both position tracking modes are covered. -/
theorem excluded {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (track : Bool) (e : ScanError)
    (hp : parseStream ts track = .error e) :
    e.ctorIdx ≠ 27 ∧ e.ctorIdx ≠ 30 ∧ e.ctorIdx ≠ 36 := by
  have safe := ActualPropertyFrontier.empty_head_from_property_separation hs
    (ActualTripleSeparation.property_separation_of_scan hs)
  have bal := ActualParserFrontier.root_balance_from_empty_head hs safe
  have node := RootParserReduction.root_node_from_blocks hs
    ((RootBlockBalanceReduction.root_blocks_iff_balance hs).2 bal)
  have bd := BoundaryOnlyFrontier.boundary_from_root hs
    (BoundaryOnlyFrontier.root_doc_from_node hs node)
  have keys := (NarrowFrontier.key_sites_iff_property hs).mpr
    (SecondPropertyClosure.property_sites_universal hs)
  exact ⟨FlowCloseReduction.expectedToken_unraised hs
      (FlowValueWitness.universal_flow_closers hs) track e hp,
    TrailingFrontier.parser_ok30 hs keys (TopBlockPayer.blockOpenAtTop _ _ hs)
      (DocumentProgress.progress_of_boundary hs bd) track e hp,
    TrailingFrontier.parser_ok36 (DocumentProgress.starts_of_boundary hs bd) track e hp⟩

open L4YAML.Tests.Guards.IffGapCensus
theorem leaves : ShapeAt 27 ∧ ShapeAt 30 ∧ ShapeAt 36 :=
  ⟨fun _ _ e hs hp h => ((excluded hs false e hp).1 h).elim,
   fun _ _ e hs hp h => ((excluded hs false e hp).2.1 h).elim,
   fun _ _ e hs hp h => ((excluded hs false e hp).2.2 h).elim⟩

example : ShapeAt 27 := UniversalShape27.shape27
example : ShapeAt 30 := CompleteParserCensus.shapeAt_30
example : ShapeAt 36 := CompleteParserCensus.shapeAt_36
#print axioms excluded
#print axioms leaves
end RowQ
