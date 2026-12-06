# Independent bounded review — MapQuestionFrame phase

Snapshot: 2026-12-06T11:11:46Z. Production worktree clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed artifact | SHA-256 |
|---|---|
| `MapQuestionFrame.lean` | `cc697a7ac3ab64a10a8a6ca70791065ffd6efdccae00af5b6aa050667dba4fe6` |
| `MapQuestionFrameFixture.lean` | `d82184d867df102423d83067fb4a02e640a3c9e0257beee09ce8eb9ed7fbb35e` |
| Fresh independent `map-question-frame-review-olean/MapQuestionFrame.olean` | `0290f707e0c85cebacebd10b6cc065b584a2f7820d813c002f028f66c60919c1` |

**Verdict: no correctness, circularity, source/event loss or unaligned width/stack-index defect found.** This is a concrete producer of one proposed phase: immediately after the specified actual block question, it retains the original mapping continuation/history and aligns the question with the actual live mapping-top register. It is not universal B, a complete owner family or a gap.

## Critical / Important / Minor findings

No actionable defects found in the bounded implementation. The representation audit below is source-level Rule 8 assessment; no production census or full qualification was run.

## Exact frame contract

`MapQuestionFrame` (`MapQuestionFrame.lean:15`–`:29`) is indexed only by source start and the current scanner state. Its four existential source positions retain the original first entry, current question, after-question slot and closed boundary. The mapping width everywhere is **`sc.currentIndent.toNat`**, accompanied by nonnegativity and actual question-column equality; no independent Nat width is stored.

The definition also pins the live scalar register to `sc.currentIndent`, requires a live line register, identifies the actual top as mapping kind, and pins the current top-index pending-key slot to that live register (`:17`–`:22`). Together these are concrete ownership-position facts, not an arbitrary guessed column or a vacuous empty mark bank. The top index is the actual projection `sc.indents.size - 1`; the top-kind equation excludes an empty stack. With the live register, the pinned pending slot is an actual nonempty mark on the current nonnegative mapping column, consistent with `RegisterWitness.markedCols_mem`.

The retained `TMapPrefix`, original full-map continuation, exact event-prefix coupling, `TSLYamlStream` and actual pending node are all preserved in the output (`:24`–`:29`). It records a live line, not the complete global `PendingKeySound.Sound` bundle or an ancestor-domain cover. It does not itself assert a remaining-run receipt, past reachability or a flow-level equation; those belong to the enclosing phase/domain requirements. Importing `RunReceipt` does not silently add such a conjunct.

## Generic producer

`mapQuestionFrame_of_step` receives the actual dispatch, no-flow/peek/correspondence, the preprocessed state's existing `SlotsOk`, `SentinelBase` and column-floor fact, the original grammar/history/event coupling and the unchanged question producer's output floor/separator prerequisites (`:34`–`:48`). It does not assume the resulting frame, a detector hit, a desired trace or an ancestor-owner family.

The width equality is derived rather than postulated (`:50`–`:56`). The actual dispatcher is reduced to `scanKey`; its existing lower bound and the upper bound from the input floor force `after.currentIndent = before.col`. `ScannerSurfCorr.col_eq` then identifies that width with the actual source question column. Nonnegativity makes the `toNat` projection faithful.

Mapping kind is also derived (`:57`–`:74`). A real push installs a mapping entry. In the no-push branch, the input floor and failed push condition force the cursor to the old top column; `scanKey_top_not_sequence` uses the actual successful key validation to rule out a sequence top. No mapping-kind or completed-frame premise is smuggled into that argument.

The explicit register comes from `scanKey_ok_explicitKey` (`:75`). The pending mark is the real `scanKey` write (`:76`–`:86`): existing slot/indent lockstep and the nonempty sentinel stack justify the actual last-index write being in bounds. This avoids relying on `Array.set!` when an empty/misaligned stack could make it a no-op. The output mark is then the same actual `explicitKeyLine`, not a separately invented line value.

The trace side comes from the previously reviewed `question_step_from_history` applied to the same actual dispatch (`:87`–`:88`). The output reuses the original source positions, entire event history, original continuation and unchanged coupling (`:89`–`:95`); only their width annotation is transported across the proved equality. Consequently prior anchor/tag/alias metadata is not truncated or reordered.

The original continuation is still an explicit semantic premise. Its universal production is not solved by this helper. It is legitimate retained origin evidence, not the desired current-frame conclusion; the proof is acyclic. No new stream continuation constructor, fresh-document restart or implicitContinue escape is introduced. Arbitrary supplied origins remain conditional; the fixture's actual bare-root origin was constructed using `TLYamlStream.single`.

## Actual fixture and structural evidence

`stateAt_bundle` (`MapQuestionFrameFixture.lean:8`–`:16`) obtains `ScanBundle` by induction over the actual scanner path, using the real seed and `ScanBundle.step`. The prepared slot alignment then follows from actual preprocessing soundness, and the sentinel base from actual preprocessing preservation (`:18`–`:22`). These structural prerequisites are not individually asserted by new native checks or reconstructed from the desired frame.

The remaining input-floor inequality is checked concretely by the new `top` native site (`:23`). `frame` (`:25`–`:27`) applies the generic producer to exactly the imported actual prepared state, dispatch, original grammar continuation and nonempty prior history.

The resulting `after` is the same state whose exact `stateAt 6 = some after` equation was independently reviewed in `TracePrefixRuntimeFixture.after_at`. The frame theorem itself does not include that reachability conjunct or depend on its `fullStepSome` proof, which is why that native site is absent from its own profile. The separate actual reachability equation remains available; this is not a synthetic-state-only fixture or a claim that frame possession alone proves reachability.

This fixture is the later root mapping question after the earlier anchored `g`/`w` entry. It retains that nonempty earlier history while deriving the mapping-top/live-register projection alignment at the real sixth scanner state. It does not instantiate every question shape or every surrounding source context.

## Rule 8 assessment

The representation uses surface positions and grammar/continuation obligations, with the actual width and mark index projected from the current scanner. It adds no independent `List Nat` of frame widths, mirrored kind array, open-time `Option ScannerState` snapshot, or free moving fuel. The event-list witnesses are actual grammar-trace indices: `TSLYamlStream` ties closed/open events to the current `goOut` pair, and the explicit equality ties prior/past to that same ordered event prefix. They are not an unconstrained alternative metadata bank.

This is consistent with the stated Rule 8 categories for this one phase. It does not certify a later combined B/BF datatype or nested ancestor family; those future representations still require their own alignment/census review. The current frame does not gain universal invariant status merely by having type `ScannerState → Prop`.

## Fresh independent compile and native boundary

To avoid a stale `.olean`, I compiled the exact current core with `-o` into a separate review output directory, then placed that directory **before** the campaign directory on the fixture's `LEAN_PATH`. Both successful checks exited **0**, with no error or `sorryAx`:

| Independent log | SHA-256 |
|---|---|
| `map-question-frame-review-core-root.log` (empty fresh core compile) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `map-question-frame-review-fixture.log` | `8db13596c502d166da3cf57c2bfa204612dec1320f6b4856624af9f5f7710812` |

The first review command required Lean's explicit `--root=/tmp/r2-producer-campaign` when producing output from a source outside the repository root. That command-path failure is preserved in `map-question-frame-review-core.log`; it was a reviewer invocation issue, not a source proof failure. The fresh retry and dependent fixture compile above are the successful qualification evidence.

The generic producer has the standard three axioms and exactly the two existing native literal-discrimination sites inherited from `dispatchBlockKey_full_prod`; no new native scanner-state equality is added by its proof. The concrete `frame` profile has the ten local native sites visible in the log: the earlier nine runtime fixture checks plus the new `top` check. It additionally inherits existing lexical proof native sites through the genuinely derived scanner bundle and preprocessing preservation (scalar/newline/space/indicator facts), as well as the two dispatch literal sites. It is therefore **not** accurately described as only the standard three or as only the earlier question-dispatch native pair. Every extra site is printed explicitly; no new authored axiom or sorry is hidden.

## Remaining boundary

Warranted here: given the declared actual question transition and retained grammar prerequisites, one can produce a phase retaining its original map context/history, exact events and real pending node, with width/top/register/pending-slot alignment read from the actual output state. The concrete actual sixth state inhabits it.

Still OPEN: universal production of the original map context/history and event coupling; preservation/phase transitions after subsequent content or values; the entire ancestor-owner family; root/sequence/property and frozen-flow alternatives; accepted-run B/BF and receipt conjunction; all R2 roots and every full gap field. This phase is useful candidate material, not a completed invariant or a detector-coverage theorem.

No source/repository/index/HEAD mutation, broad build or agent delegation was performed. Only the requested report, independent logs and freshly compiled review artifacts were written.
