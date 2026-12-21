# L4YAML qualification · 21 December 2026

Each row identifies the commit checked by the fork. The linked job verifies the checkout and tree, builds Lean, runs the native suites, checks repository gates and hygiene, builds bindings and compares the four backends. The unlimited comparison reports 869 passed and 151 skipped. Event scoring still reports 11 differences. None of these checks establishes universal parser equivalence.

## Independent candidates

The #392 branch was fast-forwarded to its tested commit. Other rows below are isolated integrations on the fork. They do not certify a different published head or a later merge.

| PR | Checked commit | Base | Adversarial checks and job |
|---|---|---|---|
| [#302](https://github.com/nasa-jpl/L4YAML/pull/302) | [41341dd4](https://github.com/metalogiclabs/L4YAML/commit/41341dd42c7bc8b8513453fd17b9e23381b6e848) | 97ac7000 | [65721/65721](https://github.com/metalogiclabs/L4YAML/actions/runs/50699393192/job/156444524401) |
| [#384](https://github.com/nasa-jpl/L4YAML/pull/384) | [eb6b0d68](https://github.com/metalogiclabs/L4YAML/commit/eb6b0d685abf42b6fa8f4507fba3fa0107264246) | 97ac7000 | [66460/66460](https://github.com/metalogiclabs/L4YAML/actions/runs/50699393192/job/156444524328) |
| [#392](https://github.com/nasa-jpl/L4YAML/pull/392) | [a0d4b885](https://github.com/metalogiclabs/L4YAML/commit/a0d4b885f0f961aeefff740a47144be268b8c8e9) | 82b201f1 | [65786/65786](https://github.com/metalogiclabs/L4YAML/actions/runs/50706663576/job/156467614417) |
| [#471](https://github.com/nasa-jpl/L4YAML/pull/471) | [94f0bedb](https://github.com/metalogiclabs/L4YAML/commit/94f0bedb03ba57b9f937dd9cfd16c42ac716d559) | 97ac7000 | [65668/65668](https://github.com/metalogiclabs/L4YAML/actions/runs/50699393192/job/156444524343) |
| [#475](https://github.com/nasa-jpl/L4YAML/pull/475) | [3aaaf05e](https://github.com/metalogiclabs/L4YAML/commit/3aaaf05eee2a500bf86b6d7b048294052096b0d9) | 97ac7000 | [65668/65668](https://github.com/metalogiclabs/L4YAML/actions/runs/50699393192/job/156444524312) |
| [#498](https://github.com/nasa-jpl/L4YAML/pull/498) | [da33c1a8](https://github.com/metalogiclabs/L4YAML/commit/da33c1a84039601f7c45e13f92eb13a7d464891b) | 97ac7000 | [65668/65668](https://github.com/metalogiclabs/L4YAML/actions/runs/50699393192/job/156444524249) |
| [#499](https://github.com/nasa-jpl/L4YAML/pull/499) | [ae0c022c](https://github.com/metalogiclabs/L4YAML/commit/ae0c022c60d7a11878366c975e2aafbf33fb8d21) | 97ac7000 | [65668/65668](https://github.com/metalogiclabs/L4YAML/actions/runs/50699393192/job/156444524066) |
| [#534](https://github.com/nasa-jpl/L4YAML/pull/534) | [4d9fecca](https://github.com/metalogiclabs/L4YAML/commit/4d9feccaea5363c9b5c848198ff4677d14968140) | 97ac7000 | [65669/65669](https://github.com/metalogiclabs/L4YAML/actions/runs/50699393192/job/156444524316) |
| [#547](https://github.com/nasa-jpl/L4YAML/pull/547) | [af4c603e](https://github.com/metalogiclabs/L4YAML/commit/af4c603e195836c2393d238620e4b8ea9382b5c6) | 97ac7000 | [65668/65668](https://github.com/metalogiclabs/L4YAML/actions/runs/50703415924/job/156457313319) |
| [#656](https://github.com/nasa-jpl/L4YAML/pull/656) | [c577e6de](https://github.com/metalogiclabs/L4YAML/commit/c577e6ded39565a969cff22e768a2469ca58b92a) | 97ac7000 | [65668/65668](https://github.com/metalogiclabs/L4YAML/actions/runs/50699393192/job/156444524333) |

- #392 reduced the trivial alternatives from 440 to 439. The proof walk went from 150,152 to 150,111 nodes. The job verified all 14 producer counts. Earlier runs failed at [CloseStackCover](https://github.com/metalogiclabs/L4YAML/actions/runs/50689828384/job/156414261504), [PuntCoverInputs](https://github.com/metalogiclabs/L4YAML/actions/runs/50695813374/job/156433212176) and [ValueLineOrigins](https://github.com/metalogiclabs/L4YAML/actions/runs/50698761980/job/156442542149). Both dependent walk counts now agree. The independent lightweight walk measured 751,803.
- #547 retains the 49 self-saves over 48 inputs. Both new kernel proofs use only propext, Classical.choice and Quot.sound. The trace wrapper inherits all 73 additional assumptions of trace_of_walk. The job checked exact axiom-set equality. The earlier matrix job failed on the profile display option. The passing job checks the same commit.
- #656 also has [a separately qualified published head](https://github.com/metalogiclabs/L4YAML/actions/runs/50706933603) at e3e6356a.

## Historical and superseded work

- [#307](https://github.com/metalogiclabs/L4YAML/actions/runs/50696809078) is a frozen draft. The before and after proofs were checked inside copies of the original modules because the declarations are private. This is a targeted proof comparison.
- [#605](https://github.com/metalogiclabs/L4YAML/actions/runs/50696535656/job/156435509922) passed a targeted proof check. Upstream [#660](https://github.com/nasa-jpl/L4YAML/pull/660) incorporated the explicit-value repair.
- [#627](https://github.com/metalogiclabs/L4YAML/actions/runs/50696535656/job/156435509962) passed the three historical witness checks. #656 supersedes it.

## Certified trace replay

| Roster | Checked commit | Base | Adversarial checks and job |
|---|---|---|---|
| [#663](https://github.com/nasa-jpl/L4YAML/pull/663) | [64af606d](https://github.com/metalogiclabs/L4YAML/commit/64af606db2f99dd8caa904ad280707267ceae24f) | 97ac7000 | [65668/65668](https://github.com/metalogiclabs/L4YAML/actions/runs/50703419787/job/156457325167) |
| [#667](https://github.com/nasa-jpl/L4YAML/pull/667) | [501d7c79](https://github.com/metalogiclabs/L4YAML/commit/501d7c790a49032f03888a9a8bd7adb4f0e5b0da) | 6b9c0870 | [65671/65671](https://github.com/metalogiclabs/L4YAML/actions/runs/50703419787/job/156457324911) |

The two jobs reused P794 derivations and checked every returned event list at the exact input. Empty batches, absent witnesses, foreign events and mixed batches fail. Each of ten reported declarations per job depends only on propext, Classical.choice and Quot.sound. Scanner refusals are kernel reductions. The enumerator runs as a search instrument. Completeness is unproved.

| Refusal | Original string | After #667 | Events |
|---|---|---|---|
| 0 | <code>- &#124;\n\t</code> | <code>&#124;\n a\n\t</code> | empty list |
| 30 | <code>&#32;-\n---</code> | unchanged | beginDocument |
| 35 | <code>[a\n:]</code> | unchanged | empty list |
| 36 | <code>&gt;\n #\n-</code> | unchanged | empty list |
| 40 | <code>&#124;\n \nx</code> | unchanged | empty list |
| 42 | <code>?\n :</code> | unchanged | empty list |

The original tab input remains refused after #667 and has no enumerated reading there. That observation alone does not prove grammar exclusion. Both rosters yield 97 leaves, 7 paid and 90 open, including 6 refuted. The replay is on the fork only.
