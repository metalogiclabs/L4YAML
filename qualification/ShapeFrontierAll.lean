import TopBlockPayer
import FlowCloseReduction
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.DocumentProgress
open L4YAML.Tests.Guards.TopBlockPayer
open L4YAML.Tests.Guards.FlowCloseReduction
namespace L4YAML.Tests.Guards.ShapeFrontierAll

lemma shape27_from_closers
    (hclosers : ∀ input ts, scanFiltered input = .ok ts → FlowClosers ts) : ShapeAt 27 :=
  fun input ts e hs hp he => (expectedToken_unraised hs (hclosers input ts hs) false e hp he).elim

/-- All three remaining shape leaves, reduced to scanner-output facts.
The block-opening location, initial stream token, and fuel budget no longer
require assumptions. A close site is only queried under the actual parser's
fuel budget and at the scanned opener. No leaf is claimed paid by this
conditional assembly. -/
lemma all_three_shapes
    (hkeys : ∀ input ts, scanFiltered input = .ok ts → KeyValueSites ts)
    (hboundary : ∀ input ts, scanFiltered input = .ok ts → AfterDocumentBoundary ts)
    (hclosers : ∀ input ts, scanFiltered input = .ok ts → FlowClosers ts) :
    ShapeAt 27 ∧ ShapeAt 30 ∧ ShapeAt 36 :=
  ⟨shape27_from_closers hclosers, paired_shape_remaining hkeys hboundary⟩

#print axioms shape27_from_closers
#print axioms all_three_shapes
end L4YAML.Tests.Guards.ShapeFrontierAll
