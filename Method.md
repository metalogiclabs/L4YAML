# Reconstructing the 38 remaining §7.7 proofs

This proves `L4YAML.Tests.Guards.Section77.parse_iff_grammar` for every input through the existing `iffGap_of_leaves` and `parse_iff_grammar_of_gap`. The conclusion is acceptance iff `ExactSurfaceLanguage input ∧ TraceWellFormed input`. It leaves document contents to the separate content theorems.

## Scope and verification of the original fork candidate

One commit on 200b83edf5853a96419ab9a84821c99c396c897a. Only the new Section77 proofs and a default target in `suite/lakefile.lean` change. The library, scanner, parser, grammar and original census are untouched. The census still lists 59 payers. The new [capstone](https://github.com/metalogiclabs/L4YAML/blob/aea4137b978a2c471bf607690068df4aa36913bc/Tests/Guards/Proofs/Section77.lean) supplies the other 38 directly.

[Clean fork CI](https://github.com/metalogiclabs/L4YAML/actions/runs/53060177168) built the candidate aea4137b978a2c471bf607690068df4aa36913bc with `lake -d suite build`, counted all 420 Section77 modules, checked the exact statement, elaborated the 97 obligations separately and ran `lake -d suite env leanchecker --fresh -v Tests.Guards.Proofs.Section77`.

`#print axioms L4YAML.Tests.Guards.Section77.parse_iff_grammar` reports `propext`, `Classical.choice`, `Quot.sound` and 75 per-call-site `native_decide` dependencies. [Full output and reproducible audit](https://github.com/metalogiclabs/L4YAML/actions/runs/53060177168/artifacts/18371804898).

This audit covers the proof-only fork candidate. [JPL #948](https://github.com/nasa-jpl/L4YAML/pull/948) independently carries the proof with Rule 7 declaration spelling and its own Lake target. The census registration, combined imports with other test modules and document-content theorems are separate questions.

## How the remaining proofs were found

The statements came from the existing census. We grouped failures by which facts were missing at the point of use, then worked backwards to the scanner or grammar step that established those facts. We tested proposed summaries against reachable cases and replayed surviving candidates against the original Lean goals. The dates of discovery differ from the order of this integration. In particular the earlier 40-leaf work included shape 28 and 41, for which this base already supplies proofs.

* **Scanner (34).** The capstone applies StreamGuardSource directly to 24 rows. StreamSites connects a refusal to a reachable position in the source. The other ten are preprocessing (0), node properties (19), landing (22), key history (25, 26), trailing input (30), stream composition (33), dangling input (36), aliases (41) and the last position (42). A suffix, column and flow depth cannot determine scalar consumption. In [this counterexample](https://github.com/metalogiclabs/L4YAML/blob/ab8e85fe48941840d396e77aaf555b9a0ee5211f/qualification/ReturnOwnerPair.lean) the same suffix `x\n- []` at column 2 and depth 0 consumes six characters at the root and one after a sequence dash. We retained the originating context. For 25 and 26, replay through the key preserves its marked slot or start stamp. For 30 and 36, the original collection frame has to survive earlier siblings and nested bodies. Inspect GrammarHistorySelection, GrammarMapSibling and GrammarSequenceSibling.
* **Parser shape (3).** We used actual filtered scanner output. FlowValueWitness supplies matching closers to UniversalShape27. ActualTripleSeparation rules out three successive properties and a property followed by an alias at the relevant sites. One separation proof gives both 30 and 36 by projection.
* **Trace (1).** The existing decomposition reduces the missing witness to an outstanding key demand. KeyContentComplete splits on the three origins, ordinary content, lookahead and matching close. Each rules out the remaining demand using the reached state and confirmed colon. This yields TraceAll without assuming a successful parse.

The [search experiment](https://github.com/metalogiclabs/L4YAML/actions/runs/51934607803) tested a learned predicate mask on 13,542 transitions from 1,914 held-out inputs. A [separate sweep](https://github.com/metalogiclabs/L4YAML/actions/runs/51963985928) reported zero candidates in 144,704 cases. Neither finite result discharged a universal obligation. The [history replay](https://github.com/metalogiclabs/L4YAML/actions/runs/51981845074) and [95-leaf replay](https://github.com/metalogiclabs/L4YAML/actions/runs/51995098146) record intermediate states on earlier trees.

## Review map and provenance

[All 419 supporting files by Lean declaration use](https://github.com/metalogiclabs/L4YAML/blob/e59e649f071ceba8aed225b613c2fcd1876f2870/Review.md). Start at the 116-line capstone for the mechanical case split. The map distinguishes main arguments and short applications, and records shared dependencies. Shape 30 and 36 are indexed at their common conjunction.

Credit Heath Sanchez (Metalogic Labs, MathGraph), building on the L4YAML team's existing statements and reductions. Heath directed the research. AI generated the Lean files with no hand edits by Heath. GitHub Actions assembled and committed the proof tree. The MathGraph experiments, surviving proof terms and CI checkpoints support the reconstruction above. There is no complete log of every discarded AI attempt.