import OwedAliasFlowFacts
open L4YAML.Tests.Guards.OwedAliasRest
open L4YAML.Tests.Guards.OwedAliasPaid
open L4YAML.Tests.Guards.OwedAliasFlowFacts
open L4YAML.Tests.Guards.OwedStepSplit
namespace L4YAML.Tests.Guards.OwedAliasThree

/-- The exact alias leaf now requires only the three grammar-read propositions.
All scanner-side obligations are proved on arbitrary actual scan prefixes. -/
theorem leaf_here_alias_from_reads
    (hFR : AliasFlowRead) (hFX : AliasFlowExplicit) (hPR : AliasPropRead) : Leaf .here .alias :=
  leaf_here_alias_from_four alias_flow_step hFR hFX hPR

#print axioms leaf_here_alias_from_reads
end L4YAML.Tests.Guards.OwedAliasThree
