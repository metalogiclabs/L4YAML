import OwedAliasFlowRead
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.OwedAliasThree
open L4YAML.Tests.Guards.OwedAliasFlowRead
open L4YAML.Tests.Guards.OwedStepSplit
namespace L4YAML.Tests.Guards.OwedAliasTwo

/-- The actual alias scanner leaf has only the explicit flow read and the
property-prefixed block read left; no extra scanner premises. -/
theorem leaf_here_alias_from_two
    (hFX : AliasFlowExplicit) (hPR : AliasPropRead) : Leaf .here .alias :=
  leaf_here_alias_from_reads alias_flow_read hFX hPR

#print axioms leaf_here_alias_from_two
end L4YAML.Tests.Guards.OwedAliasTwo
