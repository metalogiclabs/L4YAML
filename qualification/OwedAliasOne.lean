import OwedAliasPropRead
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.OwedAliasTwo
open L4YAML.Tests.Guards.OwedAliasPropRead
open L4YAML.Tests.Guards.OwedStepSplit
namespace L4YAML.Tests.Guards.OwedAliasOne

/-- The original alias scanner leaf depends only on the explicit flow
question-mark read. All other five premises are proved. -/
theorem leaf_here_alias_from_explicit
    (hFX : AliasFlowExplicit) : Leaf .here .alias :=
  leaf_here_alias_from_two hFX alias_prop_read

#print axioms leaf_here_alias_from_explicit
end L4YAML.Tests.Guards.OwedAliasOne
