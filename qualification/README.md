# SideContentRest residual: qualification preview on #810

Base: nasa-jpl/L4YAML PR #810 exact head `5d226f427fa995db75238f280f26ecb22f7e9976`. This is an evidence branch, not an integration PR.

The prior ContentRestPaid proof has been adapted to use Nicolas Rouquette's two item 937 transports, `propExcess_of_propFull` and `aliasOnProp_of_propLast`. The remaining proof is 435 lines, including the axiom print. It proves the existing `SideContentRest input` without hypotheses beyond its original statement. There is no change to the scanner or library on this branch.

Tested locally with Lean 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36:

```sh
lake build L4YAML.Proofs.Serialization.TraceOf.ContentTransports L4YAML.Proofs.Scanner.KeySlot L4YAML.Proofs.Scanner.StepFacts
export LEAN_PATH="$(lake env printenv LEAN_PATH):$(realpath qualification)"
lean --root=qualification -DautoImplicit=false -o qualification/ContentRestResidual.olean qualification/ContentRestResidual.lean
lake build Tests.Guards.Proofs.IffGapCensus
lean --root=qualification -DautoImplicit=false -o qualification/TraceSidesResidual.olean qualification/TraceSidesResidual.lean
```

All four commands exited 0 (318-job dependency build, proof compilation, 393-job dependency build, exact copied census guard with the new payer). The census checks all payer types and sorryAx absence, and confirms 25 total sides, 20 paid, 5 open versus 25/19/6 in #810. The theorem's axiom listing is the standard three plus 20 inherited native_decide call-site axioms; no sorryAx or custom axioms. Both upstream transports are called in the proof. The full repository dead-declaration census, complete native battery, documentation and CI on this preview head have not been run. No leaf or Section 7.7 closure claim.

Original evidence: https://github.com/metalogiclabs/L4YAML/tree/adaafe76f923d4ca23ac29be712fc9f77722c98c
