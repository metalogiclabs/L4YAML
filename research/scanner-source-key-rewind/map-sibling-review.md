# Independent bounded review — retained mapping sibling family

Snapshot: 2026-12-06, main HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e` (worktree clean). Files reviewed under `/tmp/r2-producer-campaign`:

| File | SHA-256 |
|---|---|
| `MapSibling.lean` | `30dac3f75889d5b1831b7a58f3e242584a36393d17e60fbfdd5842ab26f73c37` |
| `MapSiblingFixture.lean` | `a50404373c8ea03b1a07d9e3b1652baa01a0437d830b48ea300376295e57c768` |
| `MapSiblingAdversarial.lean` | `e20ccd528dd7b92ec69c2fc50e2964e03c6b54c588c0204776b67ae6166c2e55` |
| Imported `QuestionSwitchFixture.lean` | `481806c96185db60f2c66e69fc78ff2b78549b179bf0ca70f503338194a1932c` |
| Imported `/tmp/r2-current-base-check/R2Retained.lean` | `fe2a7ffd974d08f5aeaec116f3cd59833dc18a955cf0e35adc88c00c2d873811` |

Verdict: **no correctness, circularity, entry-loss, or ancestor-family weakening found in the five new generic lemmas**. The retained-parent construction is materially stronger than the preceding single-owner handoff. The fixed fixture now derives the entire source through EOF, while the old detector's failure at the reached same-width return remains an explicit negative result.

## Critical / Important / Minor findings

No actionable defects found in this snapshot. The production and universality boundaries below remain open; they are not failures of these conditional statements.

## Preservation assessment

`MapPrefix` (`MapSibling.lean:12`–`:13`) is an abbreviation for existing grammar combinators: a finite sequence of actual width-indexed complete mapping entries followed by actual indentation into the next entry. It does not introduce a new inductive datatype or replace grammar evidence with column metadata.

`MapPrefix.complete` (`:15`–`:25`) preserves every stored entry in order. In the cons case, it reconstructs the original previous entry and places the complete recursively assembled suffix under a genuine `SCompactMapTail.cons`. The current arbitrary entry and its arbitrary supplied tail survive the induction. `MapPrefix.push` (`:28`–`:33`) likewise appends the newly completed current entry/indent at the end of the original prefix, rather than replacing earlier entries. There is no nil-prefix assumption in either statement.

`mapOpening_embedAt` (`:35`–`:46`) uses the original `MapOpening` coordinates. Compact openings retain their exact source indentation; landed openings retain their actual comment span, indentation and strict width bound. Both modes are handled with the appropriate block context conversion. No finished stream or root reopening is substituted for that embedding.

`throughMapPrefixQuestion` (`:50`–`:63`) retains all three capabilities of the original parent `Slot`:

- Complete entry/tail insertion into the original parent's `complete` continuation.
- Every original column's `resume` continuation with the same embedded full map.
- The original parent's entire `retain` family for arbitrary later grammar ends and scanner states satisfying the declared coverage premise.

The use of `opening.deeper` at `:62` is the correct domain conversion: a mark below the parent is also below the child width. `question` then adds the new question's own owner and retains the older family. This is not a construction from one previously selected owner's CPS.

`throughMapPrefixValue` (`:67`–`:81`) retains the completed current explicit entry together with the whole preceding prefix inside the original map, and transfers `complete`, `resume` and `retain`. It deliberately omits the newly consumed question width from the resulting column list; the fixture's actual marks after its value scan are exactly the surviving ancestor widths. Its internal nil tail closes this particular current map completion; it does **not** erase the stored prefix. To extend another same-width sibling later, the producer must keep the original parent/opening/history and extend that history, rather than attempting to recover it from the returned value `Slot` alone.

The construction is acyclic: the new question/value slot is assembled from a strictly earlier original parent plus completed grammar history. None of its premises assumes the new owner family or the desired final stream. `Slot.retain` is preserved, not replaced with `complete` or a pointwise owner result. Lists need not be sorted or unique for the generic statements.

## Concrete family and full-input fixture

The fixture's original parent (`MapSiblingFixture.lean:13`–`:15`) is the width-2 key slot with owner columns `[2,0]`, built from the real root and compact question grammar. The width-4 map opening (`:16`–`:17`) and prior entry (`:18`–`:19`) retain the actual original question, empty key, colon and completed `w` value. The real indentation into returned `? h` is added to `history` (`:20`–`:22`). `returnedSlot` has the full `[4,2,0]` family (`:23`–`:24`); `allOwnersAtH` covers **every** mark at the actual step-7 state (`:25`–`:33`), rather than selecting just width 4.

The value-side construction keeps the same original parent and history (`:35`–`:37`). The actual step-9 scanner state is independently checked as reached, with cursor immediately after scalar `i` at column 7 and marks `[0,2]` (`:38`–`:42`). `iComplete` proves the concrete scalar grammar through arbitrary supplied comments; `allOwnersAfterI` covers both surviving marks (`:43`–`:58`). The imported step-7 controls similarly check actual reachability, cursor and marks. These concrete native controls connect the chosen fixture states to the scanner; the generic lemmas do not depend on them.

The final construction is stronger than the earlier fixture that stopped at a width-2 frame. `outerRoute` consumes the real width-2 `: y`, with the complete nested width-4 mapping and its earlier sibling retained, to obtain the width-0 return (`:61`–`:65`). `zBlock` supplies the real `z` scalar through the final newline and EOF (`:66`–`:71`). `grammar : SLYamlStream start eof` pays the actual width-0 `: z` and closes the remaining frame (`:72`–`:73`). Here `start` is the fixed input's beginning and `eof = ⟨[],0⟩`: this is a complete grammar derivation for that fixed source, not a prefix-only endpoint claim.

Native test axioms remain explicitly visible in the concrete fixture's profiles. The source's reached/cursor guards are separately compiled controls; the final grammar proof need not depend on those guard propositions to be a grammar proof. Its printed dependencies contain the actual selected reader/endpoint/mark native sites and no `sorryAx`.

## Continuation constructor assessment

No new `implicitContinue` application is introduced by these lemmas. They embed actual map entries and sibling tails into the supplied original parent. In this fixture the original parent is `downQuestion (rootQuestion ...)`, whose root map route is `nodocMapRouteF` and `SLYamlStream.single`; the two later ancestor-colon payments remain within that original document. There is no new marker-free bare-after-bare continuation or fresh-document restart used to discard earlier entries.

The generic statements remain conditional on an arbitrary supplied `Slot`. They do not independently validate all possible inherited origin proofs or promise transitive constructor freedom for arbitrary callers. Existing legitimate explicit-marker continuations are distinct from the known marker-free language loophole, as recorded in the preceding review.

## Detector negative result

I independently ran `MapSiblingAdversarial.lean`. It completed with exit 0 and reproduced:

- Reached same-width question at state 6: true.
- Entire fixed input scans successfully: true.
- Old `detectDocument` finds the initial source at state 3: true.
- Old `detectDocument` finds the returned same-width source at state 6: false.

The experiment correctly guards all four conditions; it does not treat the detector decline as a failed scanner prefix or discard it because of final rejection. The current manually retained source-family construction therefore demonstrates useful grammar preservation while **not** proving universal coverage of the old detector. No claim of a universal producer follows from this fixture.

## Independent replay evidence

Ran only these bounded checks, serially, with `/tmp/lean-4.36.0-linux/bin` and the existing private import paths:

1. `lean MapSibling.lean`: exit 0; empty `map-sibling-review-core.log`.
2. `lean MapSiblingFixture.lean`: exit 0; `map-sibling-review-fixture.log`, SHA-256 `bd813f94855f7779375c6a4b5299fa109487313899da9cfa621b71299936d4c9`.
3. `lean --run MapSiblingAdversarial.lean`: exit 0; `map-sibling-review-adversarial.log`, SHA-256 `18301d144d99e781af9af77a1df5d34fd75af285274d1b615ae2923e5ef5a8ba`.
4. `lean MapSiblingAxioms.lean`: exit 0; `map-sibling-review-axioms.log`, SHA-256 `40e080ce7ad8999fa86343d5bfee6dd012ae078cdf4978bcc39843696bba4dda`.

The five generic profiles are independently reproduced: `MapPrefix.complete` and `.push` use `[propext]`; `mapOpening_embedAt`, `throughMapPrefixQuestion` and `throughMapPrefixValue` use `[propext, Quot.sound]`. Fixture profiles contain standard axioms plus explicit native test sites, with no error or `sorryAx`.

## Exact remaining boundary

Warranted here: arbitrary finite completed sibling prefixes can be embedded back into an original parent `Slot` while retaining its full owner family; the concrete scanner-reached same-width return has all required owners; the fixed complete input has a source grammar derivation through EOF; the old detector misses this accepted reached source.

Still open: a scanner invariant that retains the original parent/opening/history for every applicable path; extraction of actual entry and key/value completion grammar at all transitions; mark-domain coverage and seed production for all source contexts; integration into the actual strict R2 producers and the event-indexed universal trace. The returned `Slot` alone does not preserve accessible history data for a future source rewrite: production must retain those original grammar components. `Steps` remains unchanged, and the demonstrated source family is not a proof that every reachable source has such a certificate. Universal B/BF, the R2 root obligations and full qualification remain OPEN.

No repository/index/HEAD mutation, broad build or agent delegation was performed. Only this report and the bounded replay logs were written.
