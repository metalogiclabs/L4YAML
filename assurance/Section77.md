# L4YAML §7.7 | MathGraph audit, 27 December 2026

This audit pins [upstream 5e2541f](https://github.com/nasa-jpl/L4YAML/commit/5e2541f96f747fcc0cac6adf55e6c2991c15a753) and [qualification 794377f](https://github.com/metalogiclabs/L4YAML/commit/794377fd23f766a54feb706dbe9aa926a9490fa6). The candidate includes the scanner and StreamBridge changes plus proof and census overlays. The working tree of the research branch by itself is not that candidate. Reconstruct it with [the pinned workflow](../.github/workflows/check77.yml). The qualification is a separate replay with Lean's own kernel. It is not an independent implementation of Lean or a third-party review.

## Claim and boundary

The [exact theorem](../qualification/DirectSection77.lean) concerns **acceptance** for every Lean String. The input must have at least one complete derivation and every such trace must be well formed. The existential prevents no-trace vacuity. This makes no promise of event formatting, preservation of composed values, equality of resolved keys or equivalence of the formal grammar to the entire [YAML 1.2.2 standard](https://yaml.org/spec/1.2.2/).

[Fresh kernel run](https://github.com/metalogiclabs/L4YAML/actions/runs/52045722561) · [expanded statements and concrete witnesses](../verification/Expanded.lean). Both roots re-elaborate and the original 97 obligations close (47 scanner, 49 shape, 1 trace). The acceptance theorem was checked again after unfolding both grammar predicates, then transported to the raw parser and to event success. The original 78 dependencies include native computation assumptions. They are not an axiom-free proof. Finite witnesses use additional native_decide calls downstream and are not inputs to the theorem.

The [initial uncached audit](https://github.com/metalogiclabs/L4YAML/actions/runs/52042300632) rebuilt the original proof modules and passed leanchecker --fresh. Its overall result was red because a new helper left two Except.isOk reductions unsolved. The final run reuses those compiled dependencies, rechecks the root declarations, closes both goals and replays DirectSection77 in a fresh environment. The 24 numbered checks instantiate the expanded equivalence using actual parser results. They are consequences of the theorem plus native computation, not separate constructive proofs of each grammar derivation.

[Additional proof](../fixtures/Bridge.lean) · [check](https://github.com/metalogiclabs/L4YAML/actions/runs/52043819437). For every parser state, accumulator, stream state and fuel the marked loop projects to the raw loop. For every input the projected document array or error is identical, and event emission succeeds exactly when raw parsing succeeds. Only propext, Classical.choice and Quot.sound occur. This leaves marker correctness and event text to a separate comparison.

## Counterexamples

[Native, grammar mirror and event observations on both trees](https://github.com/metalogiclabs/L4YAML/actions/runs/52042152703). TraceEnum is an executable mirror. Its rows alone do not prove nonmembership.

| Historical case | Both native results | Well-formed mirrored trace |
|---|---|---|
| #663, 0 | tab in indentation refused | no |
| 30 | indented empty sequence and document marker accepted | one |
| 35 | multiline implicit key refused | no |
| 36 | bare document refused | no |
| 40 | inconsistent block scalar indentation refused | no |
| 42 | explicit mapping with nested empty key accepted | one |

[Exact strings and order](../audit/Replay.lean). For [#824](https://github.com/nasa-jpl/L4YAML/pull/824) the nine positive examples produced one well-formed trace each. At the final colon the saved columns were 0,0,0,1,0,0,1,0,0. In the first example the empty value carries &a, the next empty key carries &b, and its saved column is 0. The tenth example is refused (30) with no enumerated trace. This replays the witnesses without applying the proposed test relation change. The former verdict counterexample from #648 parses as one scalar. The undefined alias and undeclared tag controls each have a trace but fail well-formedness.

[Interventions](https://github.com/metalogiclabs/L4YAML/actions/runs/52042991586) · [distinct paired rows](https://github.com/metalogiclabs/L4YAML/actions/runs/52044278650). 2,880 rows encode 2,400 distinct inputs. 789 prior successes unchanged, 1,452 shared refusals, 159 newly accepted. All changed inputs place a comment between plain scalar content and flow punctuation. A separate local check reconstructed every emitted event from the outer sequence or mapping, the scalar a and optional b, with a match on 159/159. See §6.6–6.7 for the distinction between comment lines and the indentation required when structure resumes. The historical `: [a\n\t#\n ]` fails upstream despite one well-formed mirrored trace and succeeds on the candidate. The 54 labelled/positional controls check both native paths separately.

**Specification exception.** Both trees accept empty TAG prefixes for primary, secondary and named handles, including a named handle with a trailing space and no prefix. Productions [88], [93]–[95] require a prefix. This confirms [the documented limitation](https://github.com/nasa-jpl/L4YAML/blob/5e2541f96f747fcc0cac6adf55e6c2991c15a753/Blueprint/10-limitations.md). The duplicate mapping key control also passes parsing. YAML §3.2.1.3 key equality requires a separate representation-level review. Neither observation refutes the acceptance theorem.

## The eleven event differences

The input reader in [Meta.lean](https://github.com/nasa-jpl/L4YAML/blob/5e2541f96f747fcc0cac6adf55e6c2991c15a753/Tests/SuiteRunner/Meta.lean) guesses indentation from the first line, initializes each variant independently and strips the end marker without always dropping the final newline. The [pinned suite generator](https://github.com/NicolasRouquette/yaml-test-suite/blob/478062b90533880678b1c9243891957c0f2a1b2b/bin/YAMLTestSuite.pm#L50-L111) instead skips entire marked groups, carries expected trees forward and handles the no-newline marker. Source and generator comparison with the official export's source commit found only one added fail marker in the skipped ZYU8 group.

| Source variants (zero-based) | Intervention | Result |
|---|---|---|
| 6HB6-0, DK95-3, F8F9-0 | Respect explicit block indentation <code>&#124;2</code>. The reader had truncated each to just comments or whitespace. | Existing expected trees match when the intended inputs are restored. |
| 96NN-1, JEF9-2 | Restore inherited tree from variant 0 and 1 respectively, and restore exact end of input. | Both original and restored inputs emit that tree. |
| MUS6-3/4/5/6 | Inherit variant 2's tree. | All four match. |
| ZYU8-1/3 | The generator skips this group. Use variant 0's tree as an additional diagnostic only. | Both match. |

[Independent decoded fixtures](../oracle/Eleven.lean) · [eleven-case replay](https://github.com/metalogiclabs/L4YAML/actions/runs/52043675167). Expectations were extracted from the pinned source with a separate YAML reader and the generator's inheritance rules. The Lean driver checks the origin trees, old and restored inputs, both implementations and both source trees. All eleven original byte strings differed from the decoded inputs. In eight, tree restoration alone sufficed. The original score remains 347/358. This is evidence of a fixture ingestion problem, not evidence of eleven parser failures.

[Official export](https://github.com/yaml/yaml-test-suite/tree/6ad3d2c62885d82fc349026c136ef560838fdf3d) · [fresh replay](https://github.com/metalogiclabs/L4YAML/actions/runs/52043819437). Both native pipelines on the candidate matched every expected success byte-for-byte (308) and refused all 94 designated errors. The export uses a different selection of cases from the 358-row source scorer. No claim about all YAML inputs follows from 402/402.

## A passing score can hide a changed test

[Joined rows and certificate](https://github.com/metalogiclabs/L4YAML/actions/runs/52044242873) · [finite bounds](FixtureEvidence.lean). Of 358 source rows, 354 have exported counterparts. 27 inputs differ byte-for-byte. Nine show event differences and **18 pass anyway** (11 valid and 7 invalid). Compare AVM7-0, where an empty input becomes a newline. The passing cases with byte drift are 2AUY-0, 2G84-1, 2G84-2, 2G84-3, 4RWC-0, 8G76-0, 93JH-0, AVM7-0, F2C7-0, L24T-1, SM9W-0, SM9W-1, Y79Y-4, Y79Y-5, Y79Y-6, Y79Y-7, Y79Y-8, Y79Y-9.

The [MathGraph Consequence Frontier](https://github.com/metalogiclabs/mathgraph/blob/aad8500e6671c117d71aa5804629300b6d89e671/research/consequence-frontier/frontier.py) fit and exhaustive decoder search were run locally with unit wrong-answer loss and deferral cost 10 on the same rows. Given score status, even adding acceptance cannot reduce the optimum below 18 identity errors. Adding expected-tree equality reduces the minimum to 12. These are finite in-sample minima under the stated observations. CI checks the observed histogram and Lean checks the bounds without axioms. Compare input bytes directly before relying on the result.

The [audit branch](https://github.com/metalogiclabs/L4YAML/tree/test/section77-audit) leaves upstream and the original qualification commits untouched. Recommended next change is a focused fixture-reader regression with the source score and export score reported separately.
