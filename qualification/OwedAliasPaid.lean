import OwedPropertyFront
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.OwedAliasProperty
open L4YAML.Tests.Guards.OwedPropertyFront
open L4YAML.Tests.Guards.OwedStepSplit
namespace L4YAML.Tests.Guards.OwedAliasPaid

/-- The exact original alias leaf now has four, not six, open premises.
The other two were universally paid on the actual scanner. -/
theorem leaf_here_alias_from_four
    (hFS : AliasFlowStep) (hFR : AliasFlowRead) (hFX : AliasFlowExplicit)
    (hPR : AliasPropRead) : Leaf .here .alias :=
  leaf_here_alias_of hFS hFR hFX alias_prop_allowed alias_prop_front hPR

#print axioms leaf_here_alias_from_four
end L4YAML.Tests.Guards.OwedAliasPaid
