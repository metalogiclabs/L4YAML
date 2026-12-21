# L4YAML qualification after the document-marker repair

The table binds each published head to the base actually checked by the fork. The job logs print the full checkout SHA and tree. The last column is a separate GitHub mergeability snapshot against `43a75419ea3ee1aa85ce8c563638e20199d33ead`. A clean merge does not certify the resulting tree. Earlier PR descriptions may reference older runs. Upstream edits returned HTTP 403.

| PR | Qualified commit | Base | Adversarial checks and job | Merge |
|---|---|---|---|---|
| [#302](https://github.com/nasa-jpl/L4YAML/pull/302) | [0c2dae304](https://github.com/metalogiclabs/L4YAML/commit/0c2dae3044aca77955808546b582c9f03f25df44) | 43a75419e | [65732/65732](https://github.com/metalogiclabs/L4YAML/actions/runs/50782412463/job/156711878947) | clean |
| [#384](https://github.com/nasa-jpl/L4YAML/pull/384) | [dda97234b](https://github.com/metalogiclabs/L4YAML/commit/dda97234bc2bfa980582bd47020fdfce92d48488) | 43a75419e | [66471/66471](https://github.com/metalogiclabs/L4YAML/actions/runs/50782412463/job/156711879333) | clean |
| [#392](https://github.com/nasa-jpl/L4YAML/pull/392) | [772364831](https://github.com/metalogiclabs/L4YAML/commit/772364831ab2f49ddb07c049deedad36c68437e5) | 43a75419e | [65794/65794](https://github.com/metalogiclabs/L4YAML/actions/runs/50782412463/job/156711879482) | clean |
| [#471](https://github.com/nasa-jpl/L4YAML/pull/471) | [bb7f92575](https://github.com/metalogiclabs/L4YAML/commit/bb7f92575a0ff2f4ae133882638a846b98cc0890) | 43a75419e | [65679/65679](https://github.com/metalogiclabs/L4YAML/actions/runs/50782412463/job/156711879427) | clean |
| [#475](https://github.com/nasa-jpl/L4YAML/pull/475) | [9fdf938c9](https://github.com/metalogiclabs/L4YAML/commit/9fdf938c9824a141590a0f487f18eb1e59babd88) | 2b935b02f | [65679/65679](https://github.com/metalogiclabs/L4YAML/actions/runs/50770297707/job/156671067579) | clean |
| [#498](https://github.com/nasa-jpl/L4YAML/pull/498) | [3194787b0](https://github.com/metalogiclabs/L4YAML/commit/3194787b0c534704fa6e69fab3125e272c02e1a1) | 393fc1899 | [65671/65671](https://github.com/metalogiclabs/L4YAML/actions/runs/50722200948/job/156516802039) | clean |
| [#499](https://github.com/nasa-jpl/L4YAML/pull/499) | [904768471](https://github.com/metalogiclabs/L4YAML/commit/904768471d18a6992aadbddfdd36155b58cc6434) | 1635610d8 | [65675/65675](https://github.com/metalogiclabs/L4YAML/actions/runs/50725677471/job/156527831205) | clean |
| [#534](https://github.com/nasa-jpl/L4YAML/pull/534) | [942c1add1](https://github.com/metalogiclabs/L4YAML/commit/942c1add19402e58fab5440f8774c430e9761d47) | 43a75419e | [65680/65680](https://github.com/metalogiclabs/L4YAML/actions/runs/50792281456/job/156745244812) | clean |
| [#547](https://github.com/nasa-jpl/L4YAML/pull/547) | [7aa0a9268](https://github.com/metalogiclabs/L4YAML/commit/7aa0a92687ebed00f298ebea65f3140c5c46beff) | 393fc1899 | [65671/65671](https://github.com/metalogiclabs/L4YAML/actions/runs/50722200948/job/156516801916) | clean |
| #663 replay | [3a40c8241](https://github.com/metalogiclabs/L4YAML/commit/3a40c8241aafea53836a6ec76bf2c1dc17f621b3) | 43a75419e | [65679/65679](https://github.com/metalogiclabs/L4YAML/actions/runs/50775522213/job/156688586925) | fork only |

Each listed job passed the full Lean build, native and adversarial suites, census and hygiene checks, C/Python/Rust bindings and cross-language corpus. Zero sorries and zero unvalidated axioms. The repository replay-validated 733 nonstandard axioms. On the unlimited profile, all four backends matched with 869 passed, 0 failed and 151 skipped. The other profiles retain documented differences in acceptance across policies. The separate event score still has 11 mismatches. These results cover the tested commits and settings only.

## What changed

- #392 checks both the base and candidate walks. Nodes moved from 150,173 to 150,132. The pending block producer shed 73 nodes, monotonicity added 12 and twelve relays added 20. The measured difference map equals all 14 expected deltas. The separate liteNodes count moved from 752,273 to 752,366.
- #475 closes EOF from the existing invariant. #499 carries the property events preceding a matching flow close. Its [earlier failure](https://github.com/metalogiclabs/L4YAML/actions/runs/50722200948/job/156516802059) exposed that missing premise.
- #534 supplies the new non-marker premise from the colon at both saved-key landings. [Missing premise](https://github.com/metalogiclabs/L4YAML/actions/runs/50782412463/job/156711879397) and [unqualified helper](https://github.com/metalogiclabs/L4YAML/actions/runs/50788320590/job/156731912480) explain the failed runs. Use the replacement job in the table.
- #547 covers all 49 self-saved steps. Its two local proofs use only standard Lean axioms. The trace wrapper inherits 73 other assumptions from the upstream walk theorem.
- Draft #307 stays on its experimental base. The [before and after proofs](https://github.com/metalogiclabs/L4YAML/actions/runs/50696809078) passed for the frozen comparison, including head `26baf55ec`. Its evidence is scoped to that experiment.
- #605 was superseded by #660. #627 and #656 were closed after #674. [Lean equivalence and family proofs](https://github.com/metalogiclabs/L4YAML/actions/runs/50730766005) and [independent qualification](https://github.com/metalogiclabs/L4YAML/actions/runs/50730987120) support omitting the redundant guard.

## Replay lineage

[Earlier qualification](https://github.com/metalogiclabs/L4YAML/blob/da619620536de0117de218a86a31ee0ca0254504/evidence/qualification-20261221.md) records the original work. [All six original readings](https://github.com/metalogiclabs/L4YAML/actions/runs/50703419787/job/156457325167) and [the six after replacing case 0](https://github.com/metalogiclabs/L4YAML/actions/runs/50703419787/job/156457324911) replayed. [Three persisted through #683](https://github.com/metalogiclabs/L4YAML/actions/runs/50770297707/job/156671066957). The latest replay in the table uses #681 at 43a75419. The numbered cases are scanner codes.

| Code | Original string, escaped | Observation on 43a75419 |
|---|---|---|
| 0 | "- \|\n\t" | Empty enumeration and scanner refusal |
| 30 | " -\n---" | Certified reading matches scanner events |
| 35 | "[a\n:]" | Certified reading, well formed, scan refused |
| 36 | ">\n #\n-" | Empty enumeration and scanner refusal |
| 40 | "\|\n \nx" | Empty enumeration and scanner refusal |
| 42 | "?\n :" | Certified reading, well formed, scan refused |

## Proposed upstream change

[Compare the two files](https://github.com/nasa-jpl/L4YAML/compare/fix-a-grammar-completeness...metalogiclabs:L4YAML:test/certified-trace-replay?expand=1). GitHub refused creation of the upstream PR. The following description is ready for review.

| kind | moved | reading |
|---|---:|---|
| directed (roster fields with a goal) | 1 | away from 0, requires owner review |
| population (readings without a target) | 0 | unchanged |

`IffGapCensus.refuted` moves from 0 to 2. The two witnesses are already in the grammar. This registers their refuters. **97 leaves, 7 paid, 90 open** stay unchanged against `43a75419`.

This test-only change reuses `Tests.TraceEnum.traces` and P794. Successful replay requires a nonempty result and a typed `TraceOf` witness for every reported event list on the same input. Empty, foreign, missing and mixed batches fail. Search completeness is not assumed.

- Codes 35 and 42 still yield well-formed derivations and scanner refusals. These refute their `ScansAt` statements, `IffAt` and `IffGap` on those inputs.
- For code 30, `marker_agrees` checks the scanner events against the original `beginDocument` reading after #681.
- Codes 0, 36 and 40 retain scanner-refusal and empty-search guards after #674. Empty search does not prove exclusion. The original and #667 replacement inputs for 0 are both covered.

[Original #663 and replacement rosters](https://github.com/metalogiclabs/L4YAML/actions/runs/50703419787) and [qualification after #681](https://github.com/metalogiclabs/L4YAML/actions/runs/50775522213/job/156688586925). Seven axiom profiles use only standard Lean axioms. No grammar, parser, scanner or enumerator changes.
