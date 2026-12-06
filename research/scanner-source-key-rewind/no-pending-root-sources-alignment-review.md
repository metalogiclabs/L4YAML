# Independent bounded addendum — exposed root S/T/history/slot identity

Snapshot: 2026-12-06T14:57:02Z. Production worktree remained clean at unchanged HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed artifact | SHA-256 |
|---|---|
| Strengthened `NoPendingRootSources.lean` | `03e3c7fb5896dd21000431d2fa413f26359034e787f67aef4a243e92043b4ceb` |
| Unchanged `NoPendingRootSourcesAxioms.lean` | `0990a79e652a2d1cd0703278c8e87ba2189d64e558b36d6077597b9028f70394` |
| Revised `NoPendingRootSourcesFixture.lean` | `149c184c8a8c467e9818f0cb778ec3aceb474d4c2a217381205ffd1aac423249` |
| Fresh independent core artifact | `906087e67579a95be5908aaebd22c3335e17c4897dc8ea9a1c8962a2453032b7` |

**Verdict: no actionable defect found.** The explicit root packet now exposes the advertised nil history and actual empty-event T stream/pending state at the same source slot as its S source. This resolves the prior packet-level identity limitation for consumers of this root branch without adding an output-state assumption.

## Exact strengthening and sufficient exported identity

`RootQuestionProduced` (`NoPendingRootSources.lean:14`–`:23`) now retains, under the same existential question/slot/actual-top-row binders:

- the original S MapSource and own ParentSlot;
- the whole TCompactMap continuation at that actual row width and question;
- a typed `TMapPrefix width question question []`;
- an actual `TSLYamlStream start sc block [] [] []` and `TPendingNode start sc false block slot [] [] []` sharing that same block, state and **slot**.

The question is still linked to this slot by the actual `?` literal, the slot is still linked to the actual after state by ScannerSurfCorr, and its column still equals the actual top-row width. Thus a root consumer can name the S/T whole-map first point, typed nil event history and coupled empty-event pending frontier together, rather than selecting an unrelated existential frame frontier. The state proof includes actual TokenEvents coupling; empty event lists are in the result type, not merely choices made invisibly inside the proof.

`TMapPrefix question question []` is the legitimate typed nil history for the newly opened first root entry. It asserts no additional scanner transition or completed-key history. The source continuation still accepts the arbitrary complete map and its full event list from this shared first point.

**The separate MapQuestionFrame conjunct still hides its own existential first/prior/past/state choices.** The strengthened packet does not export equalities identifying every one of those internal witnesses with this explicit packet. That prior caveat remains accurate for consumers that insist on destructing that separate frame. Consumers of the newly explicit root packet have the advertised source/history/event/slot identities without needing those frame-witness equalities. This is not a complete shared-history carrier for all future phases.

## Proof provenance and no stronger assumed output

The only implementation change in the producer (`NoPendingRootSources.lean:214`–`:223`) invokes the already reviewed `question_step_from_history` on the **same** derived active before state, correspondence, real raw question dispatch, original whole-map route, nil history, exact empty-event coupling, floor and NextIsSep. Those facts were already established from the before root/seed facts and actual preprocessing. No desired after T stream, pending node, new equality, final TraceOf or source/history frame is added as a premise.

That real producer returns a traceSlot and its after correspondence. Existing ScannerSurfCorr_unique proves that it equals the root S factory's slot, because both correspond to the **same actual after state**. Uniqueness is proved from actual characters-from-offset and column equality; it is not a native slot-equality assertion or a proof-irrelevance identification of different existential witnesses. Substitution transports the returned TPendingNode to the S slot explicitly.

The returned typed history is directly `TStar.nil` at the same question/actual width. The actual T stream and pending node are returned at the common before park `position`; both share that block witness in the output. The earlier derived prefix, indentation, row metadata, width casts and event transport are unchanged. No source/context restart or implicitContinue branch is added.

## Revised fixture actually consumes the aligned packet

The BOM + Unicode `# café` comment + blank-line + two-space root fixture still calls only seed_question_sources (`NoPendingRootSourcesFixture.lean:35`). Its `trace` now destructs the **aligned packet's** slot, correspondence, actual T state and pending node, then constructs TDepth0 directly (`:36`–`:38`). It no longer extracts TDepth0 from the separate MapQuestionFrame's existential pending state.

`ownSlotPays` still consumes the same newly created ParentSlot (`:43`–`:60`), deriving fixed width from actual cursor/literal alignment and kind/own mark from the generic actual-top frame helpers. Its tuple pattern is updated to skip the additional aligned outputs; no old source/grammar proof or new native metadata oracle is introduced. The actual full-step/prefix-1 and scan/parser acceptance controls remain unchanged.

This supplies concrete use of the aligned frontier and S payment while preserving the previous distinction: the lemma named trace proves prefix TDepth0, and the EOF result is S grammar. No finished TraceOf or global gap follows from their coexistence.

## Fresh bounded replay and axioms

Freshly compiled the changed core with Lean 4.36 `-o` into the separate `no-pending-root-sources-alignment-review-olean` directory, then replayed the unchanged axiom file and revised fixture serially with that fresh artifact first. All three processes exited **0**, with no errors, warnings or sorryAx.

All nine generic profiles remain unchanged: seven standard-only helpers, and two producers with the standard three plus exactly the two existing dispatchBlockKey_full_prod native sites. The concrete produced/trace profiles still add only prepFound, prepChar and found; the EOF payment still adds only cursor. The axiom and fixture log hashes are identical to the earlier profiles: alignment adds no native site or stronger assumed output.

| Independent log | SHA-256 |
|---|---|
| `no-pending-root-sources-alignment-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `no-pending-root-sources-alignment-review-axioms.log` | `a3c57ad343dcb1662474a8dbda135ad1100e169b8b368d22eba2e7a35262d828` |
| `no-pending-root-sources-alignment-review-fixture.log` | `e450d8bbe9976defe99f3c710f601cbdcccb0607eb44f65f102f9e972aeb0ec4` |

The malformed temporary tuple attempt remains in `no-pending-root-sources-aligned-fixture.log` as a failed elaboration reading. It is not the current fresh replay. The preserved pre-alignment directory hashes independently match core `fef5c4b0df6ca67293808af0fddbaec9494d41ea5dbf82d141de6d7fcfa2246c` and fixture `ccc5361189e4e3fd1d503ad2c94311e4d1d5d597cec8b26a943335fd1c5cd801`; the original no-pending-root-sources-review.md was not overwritten.

## Remaining boundary

Warranted: the root factory exposes an explicitly aligned S/T whole-map first point, actual width/top row, nil typed history and empty-event actual pending state at one common slot, all derived from the previously established seed/before facts and real preprocessing/dispatch.

Still OPEN: identities of the separate opaque MapQuestionFrame's internal witnesses when required, all future active histories/phases, full scanner routing/case partition, B/BF, remaining critical R2 roots, full gap and strict production consumption. Zero obligations retired. No production/source/index/HEAD mutation, proof development or broad build was performed; only this addendum report, three bounded logs and a fresh review artifact were written.
