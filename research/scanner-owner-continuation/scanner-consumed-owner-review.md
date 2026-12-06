# Independent review: consumed inherited-key mapping owner

Reviewed base `f96493362601f742835d12f218046e74d67e572b` → head `6c09ced2267e400820b1c9ce710d9a6263c6c170` in `/workspace/scratch/6c2d6aafbd92/l4yaml-completion`.

Verdict: the narrow proof extraction is sound on source inspection, has a real consumer, and introduces no observed circularity. One integration qualification issue remains. This review does not establish universal invariant B, the three R2 root obligations, the remaining opening obligations, or full project qualification.

## Critical

None found.

## Important

1. **The added exported declaration changes hard-pinned censuses, but this commit does not reconcile them.** `L4YAML/Proofs/Production/StreamAccum.lean:23182` adds a public declaration with six proposition premises, including a successful `scanValue` equation. `Tests/Guards/Proofs/HypothesisReaderCensus.lean:710`–`:750` enumerates every authored declaration in the StreamAccum module and hard-fails when its constant/declaration/binder tally differs; its existing pin is at `:650`–`:664`. The corresponding peeled census has its unchanged pin at `Tests/Guards/Proofs/PremiseNecessityCensus.lean:392`–`:419` and comparison at `:473`. The scanner step-holder census also selects the new successful `scanValue` premise (`Tests/Guards/Proofs/DispatchPrice.lean:149`–`:187`), against its unchanged `expectedSteps` pin at `:438`. A production-module build does not run these gates. Reconcile measured census changes and rerun the affected gates before treating the commit as merge-qualified. This is a source-derived integration finding; I did not execute the guards or invent replacement tally values. No new module is introduced, so an import-closure/module-count increase is not implied by this change.

## Minor

No additional actionable code defect found.

## Soundness and scope assessment

- `mappingOwner_of_consumed_key` obtains validation from actual `scanValue` success (`StreamAccum.lean:23190`). The inherited-offset and same-line hypotheses exclude both key-clearing branches (`:23191`–`:23204`); the existing field lemmas transport the stack and flow state. The missing-stack branch is impossible because `currentIndent = -1` cannot equal a natural key column (`:23207`–`:23210`). The nonempty branch returns the actual `back?` entry and applies the existing validation-derived `scanValue_top_not_sequence` (`:23211`–`:23218`). Neither conclusion nor a mapping-owner premise is assumed.
- `seqTopKey_refuted_at_colon` retains exactly its previous assumptions and conclusion (`:23227`–`:23231`). The hypothetical sequence face supplies only the top-column equality, not mapping kind. The returned owner is identified with the same actual top and gives the contradiction (`:23239`–`:23245`). No circular owner assumption is used.
- The fact is an extraction/repackaging of the prior consumer proof and the existing `PreprocessIndentStable.scanValue_top_not_sequence` export, rather than a new restriction on scanner behavior. It is still a useful export: callers receive an actual top witness directly from successful raw `scanValue`, without separately supplying a top witness and validation on the key-cleared state. `IndentStackCover.landing_mem_of_value` additionally requires frame coverage and returns frame membership, so it is not an existing duplicate of this signature. The new helper has an actual production caller, rather than being unused scaffolding.
- The theorem is local to the state immediately before the consuming value scan. It does not show ownership at an earlier flow opening, guarantee a later consuming colon, or transport ownership backward through an arbitrary continuation. In particular `h_at` remains a premise; this change does not supply it for all residual openings.

## Test review and evidence boundary

- The opening census uses `P166.reachedSteps`, which retains successful prefixes of inputs that later fail. It therefore does not silently delete the ownerless opening in `-\n[a]: b`. Its quantities count opening observations over the input rows, not a proved universal domain or distinct input strings.
- `commitsKey` (`Tests/AdversarialInstantiation.lean:25507`–`:25517`) checks an actual successful reached step with a final `.value`, a cleared reservation, a later colon offset, and the original reservation's token index and source offset. The ownership requirement is checked by the predicate; it is not used to filter which openings enter the census. A missing owner or missing consuming colon therefore contributes a failure for a successful-scan opening.
- `checkedColonOwners` (`:25578`–`:25596`) mirrors the theorem's six hypotheses and checks the actual top entry as its conclusion, without an ownership precondition or a final whole-input acceptance condition. The explicit applicable-count pin at `:25629` prevents an all-inapplicable green result. These are real reached colon states, a finite subset of the raw-state theorem's universal scope.
- The refusal control (`:25600`–`:25608`) inspects post-states of successful reached steps, allowing it to inspect the terminal state before the next failing colon. It calls `scanValue` on the unmodified actual preprocessed sequence-top state and checks the expected refusal. The withdrawal controls are explicitly labeled synthetic predicate controls, not reachable counterexamples.
- The pins assert 5,600 rows, 905 residual opening observations, 699 successful-scan observations, 205 ownerless observations, and 904 applicable accepted-colon observations with zero failures. I inspected the predicates and their nonvacuity pins; I did not independently execute these counts. The new checks are in the runtime `testOwnerContinuation` function (`:25613`), called by `collectTests`; compiling the executable alone does not establish that these runtime pins passed. The requester reported earlier finite-experiment and axiom results, but the revised integrated executable run was still pending when this review was assigned.

## Deliberately not performed

- No broad Lake build, census re-pin, proof rerun, source edit, index edit, branch/HEAD change, or additional agent delegation. These would violate the requested read-only/resource boundary or duplicate the requester's ongoing build.
- No standalone Lean probe: the new proof is a small extraction of the existing proof, and its source dependencies were sufficient to assess the suspected circularity and witness construction. The requester's production-build and standard-three-axiom evidence were not independently reproduced by this review.
- No closure claim for invariant B, R2, all opening cases, capstone 7.7, or the full research objective. The accepted-colon witness leaves those broader producer/continuation obligations outside this diff.

Worktree/index/HEAD were left unchanged; the only written file is this requested report in `/tmp`.
