Closes the remaining 38 leaves of the existing §7.7 census on `200b83ed`. The [capstone](https://github.com/metalogiclabs/L4YAML/blob/aea4137b978a2c471bf607690068df4aa36913bc/Tests/Guards/Proofs/Section77.lean) uses `iffGap_of_leaves` and `parse_iff_grammar_of_gap` unchanged.

```lean
lemma parse_iff_grammar (input : String) :
    (∃ docs, parseYaml input = .ok docs) ↔ ExactSurfaceLanguage input ∧ TraceWellFormed input
```

This states acceptance only. All 420 proof files (419 supporting modules and one capstone) are byte-identical to the proof in `83604332`. The only other change adds a default library target in `suite/lakefile.lean`. No library, scanner, parser, grammar, census or fixture changes. No fixes from other branches.

## Verification

[Default build](https://github.com/metalogiclabs/L4YAML/actions/runs/53060177168) · [Independent statement checks, kernel replay and file map](https://github.com/metalogiclabs/L4YAML/actions/runs/53066522423)

Lean 4.37.1. `lake -d suite build` completed 4,637 jobs and emitted all 420 proof modules. Each of the 97 leaf types was separately elaborated, followed by `leanchecker --fresh`. The [full #print axioms output](https://github.com/metalogiclabs/L4YAML/blob/b54d25d5c1630e537f5061c896b5ad7a3bd8ad69/Axioms.txt) lists propext, Classical.choice, Quot.sound and 75 per-call-site native_decide axioms in the existing L4YAML library. There are no other axioms. [Build log, exact 97 checks and per-leaf declaration lists](https://github.com/metalogiclabs/L4YAML/actions/runs/53060177168/artifacts/18371804898).

## Review path

The leaf types come from your census. The search worked backwards from each error to the last reachable transition that could produce it, then grouped cases by the facts needed to rule out that transition. The split here is 34 scanner, 3 parser shape and 1 trace. The 59 existing proofs stay in use.

* **Scans.** Start with `StreamGuardSource` for the common cases. `GrammarHistorySelection.line_history_iff_stamp` narrows line history to a specific exclusion. At the relevant reachable block sites, an implicit value must not already carry the current line stamp. The question/dash part feeds 25 and the combined result feeds 26. This avoids retaining all earlier lines. `GrammarStreamClosure` handles 33. For 30 and 36, follow `GrammarTrailingClosure` and `GrammarDanglingClosure` back to their cursor witnesses. They distinguish a live collection from a document boundary, including at end of input.
* **Shape.** Restrict the proof to arrays actually produced by a successful filtered scan. For 27, `FlowValueWitness` transports a witness through filtering, `ShapeFrontierAll` uses the resulting closer guarantee and `UniversalShape27` applies it. For 30 and 36, `ActualTripleSeparation` excludes three consecutive properties and property followed by alias at the relevant sites. Both conclusions are projections of `actual_last_two`. An arbitrary token array need not have these properties.
* **Trace.** `CloseKeyRoute.remaining_key_demand_iff` combines three key-side conditions into one demand for an inherited colon. `KeyContentComplete.remaining_key_demand_all` separates content, property lookahead and matching-close origins. Follow `KeyCloseComplete` for the last one. `ContentComplete806` supplies the remaining content argument. This avoids three independent proofs of a shared obligation.

[File-by-file review index](https://github.com/metalogiclabs/L4YAML/blob/e59e649f071ceba8aed225b613c2fcd1876f2870/Review.md) — The Lean walk follows proof-term references separately for each new leaf. 263 modules support scans alone, 121 shape alone and 24 trace alone. Ten are shared by scans and shape, one by scans and trace. The 116-line root is mechanical wiring. All 419 supporting files contribute to the term.

## How this was produced

Credit to Heath Sanchez (Metalogic Labs / MathGraph) for the contribution, building on the L4YAML team's formalization, census and decomposition. AI-assisted Lean development under Heath's direction. The GitHub Actions bot assembled and committed the result. Heath directed the research. AI generated the Lean files and Heath made no manual edits to them. The scripts rewrote imports, assembled the case splits and reduced the source. The account above reconstructs the argument from the proofs and recorded experiments. There is no complete log of every exploratory choice.

The [assembly script](https://github.com/metalogiclabs/L4YAML/blob/98c4e75ad8fe19595c51f9a423451712ecb4e35d/close.py) reads the existing payers, selects the remaining proof declarations, and checks that MathGraph's dependency closure agrees with a separate import walk. Withdrawing the target leaves no warranted modules in that model. This verifies dependency selection. It does not establish autonomous invention of every lemma or global minimality.

Import reachability retained too much. A [Lean declaration walk](https://github.com/metalogiclabs/L4YAML/blob/98c4e75ad8fe19595c51f9a423451712ecb4e35d/Dependencies.lean) and [source reduction](https://github.com/metalogiclabs/L4YAML/blob/98c4e75ad8fe19595c51f9a423451712ecb4e35d/trim.py) removed 91 files from the 511-file version. An [earlier reduction failed to rebuild](https://github.com/metalogiclabs/L4YAML/actions/runs/53032667411). We kept only the [rebuilt and replayed reduction](https://github.com/metalogiclabs/L4YAML/actions/runs/53037788839), 104,189 → 81,053 proof lines.
