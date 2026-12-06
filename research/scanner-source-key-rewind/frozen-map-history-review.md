# Independent bounded review — FrozenMapHistory

Snapshot: 2026-12-06T11:20:29Z. Production worktree clean at HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed artifact | SHA-256 |
|---|---|
| `FrozenMapHistory.lean` | `2921d71fcb861087f292fbeaffb0c3f47a1f77c727619dcedc6cf7cfc6bbe460` |
| `FrozenMapHistoryAxioms.lean` | `ec76f010d1857c1bcedd0638217b0a071d693ce0fc02fb1de63f23bec261908a` |
| `FrozenMapHistoryFixture.lean` | `0affbd7f37eaf912176b989169269be62d907ee763bc7a2becd4c31671041d5e` |
| Fresh review `FrozenMapHistory.olean` | `80d2f5932561808ef71c9bd7ad5695609fef0c377ad4d209bb1233d0fa9ec357` |

**Verdict: no correctness, missing-hypothesis, circularity or projection-alignment defect found in the stated component.** The new full-step pending-key equality genuinely follows from actual successful steps whose input is in flow, with no output-flow assumption. This supports freezing the typed original map history through the outer close. It does not recover active key/value syntax, actual current event accumulation, or a full BF.

## Critical / Important / Minor findings

No actionable defects found. Fixture coverage and intended omissions are stated below rather than promoted into stronger guarantees.

## Exact frozen contract and Rule 8

`FrozenMapHistory` (`FrozenMapHistory.lean:14`–`:23`) retains actual source anchors, typed `TMapPrefix` history, its event index and a whole-map source continuation. Its width remains the current scanner projection `sc.currentIndent.toNat`, with nonnegativity and equality to the retained question's source column. The current actual stack top must be mapping kind, and its actual pending-key slot must contain a mark.

It intentionally does not retain a scanner snapshot, current cursor correspondence, live explicit-key register, closed/open event accumulator, pending handle pair, or current pending-node trace. The `slot` witness is a source position after the original question, not a claim that the current scanner still stands there. Original source positions are allowed grammar anchors; no `ScannerState` snapshot, independent width register, mirrored stack or free column-list bank is introduced. History events remain indexed by actual grammar derivations, but there is **no current `goOut` event equality** in this component.

`of_question` (`:25`–`:30`) is a valid forgetful projection of the earlier question phase. The actual top-slot equality and live-line fact imply the required nonempty joined mark. Dropping the original scalar register equality is appropriate for flow, where the live register can change while the block mark remains. This projection does not establish opening-transition preservation by itself.

`transport` (`:32`–`:43`) has exactly the hypotheses its contract needs: equal actual indentation arrays and equal actual pending-key arrays. These give identical current widths, top kinds, top indices and mark presence; source grammar/history/continuation witnesses are copied unchanged. No equality of current input, cursor, explicit-key register or event accumulators is needed to prove this *restricted* predicate, because those properties are absent from it. Its wider transport domain must not be mistaken for preservation of a complete scanner/source correspondence or trace state.

This representation is consistent with the reviewed Rule 8 categories for this component. That does not pre-certify a future BF with additional fields, or a production census result.

## Actual flow-step preservation

`preprocess_flow` and `flow_dispatch` (`:45`–`:57`) combine actual existing array-equality lemmas. The flow dispatcher itself preserves these arrays, so its local transport need not add a redundant input-flow premise. The full-step theorem does require flow at the input.

`structural_flow_pendingKeys` (`:59`–`:81`) handles the structural dispatcher without assuming it falls through. The existing structural checks reject under-indented content and document markers in flow; possible directive processing is handled through the actual successful `scanDirective` preservation theorem. Thus no structural success branch is silently ignored.

`flow_step_pendingKeys` (`:85`–`:127`) follows the real `scanNextToken` control flow. It preserves pending keys across actual preprocessing, proves that preprocessing preserves the flow level, handles structural success, transports through the directive-flag reset, and covers flow, block-indicator and content dispatch. Its fallthrough/guard cases are discharged from the actual success equation. There is no assumption of a particular character, lexer arm, valid source frame, or future scan receipt hidden in the array equality.

The conclusion is equality of the **entire actual pending-key array**, not merely persistence of one convenient mark. In particular, there is no `after.inFlow = true` premise. Combined with `FlowSync.scanNextToken_indents_of_inFlow` (`FlowSync.lean:282`–`:319`), `FrozenMapHistory.flow_step` (`:129`–`:133`) therefore covers every successful step beginning in flow, including the one whose output returns to depth zero. It does not apply to the subsequent block-context step without a separate argument.

The seven generic proofs are acyclic and independent of native observations. None invokes a desired grammar trace, semantic BF preservation, detector coverage, or the unpaid gap. No stream continuation constructor is added by the transport proof; inherited source continuations remain conditional evidence.

## Positive fixture and non-vacuity

The fixture uses actual accepted input `? [a]\n: b\n`. `opened` is obtained from the genuine `prefixAt input 2` with `Option.get` and an explicit reachability proof (`FrozenMapHistoryFixture.lean:10`–`:11`). Native checks pin positive flow, nonnegative width zero, actual mapping top and actual top pending mark; another compiled guard checks full scanner acceptance (`:12`–`:17`). There is no default state or all-inapplicable success path.

`frozen_open` (`:19`–`:28`) constructs the actual bare-root grammar continuation through `TLYamlStream.single`. Its stored prefix is nil, which is appropriate for the first root question. It does not invoke `of_question` or prove a general opening transfer from a previously maintained `MapQuestionFrame`; it directly constructs this particular opened state's frozen component.

The next scalar and closing states are obtained from actual full `scanNextToken` successes (`:30`–`:38`). The middle input is separately checked to remain in flow, and `closedFlow` checks that the final output is at flow depth zero (`:34`, `:39`). Two applications of the generic full-step preservation lemma then produce `frozen_middle` and `frozen_closed` (`:41`–`:42`). These are real scalar/outer-close transitions after a reached opening, not synthetic array perturbations.

The `closedFlow` and full-input acceptance guards are separately checked facts, not dependencies needed by `frozen_closed`; their absence from that declaration's printed profile is expected. Its actual starting context/history is constructed, not assumed. The fixture has empty prior history and silent scalar content: it does not by itself demonstrate nonempty historical metadata or coupling newly generated flow events to a current accumulator. Arbitrary history preservation is the generic theorem's proved statement, not a larger empirical coverage claim about this single fixture.

## Fresh independent replay and axioms

Compiled the current core with `-o` into a separate review output directory using Lean 4.36 and an explicit campaign package root. Then replayed the axioms and fixture serially with that fresh directory before the campaign path, preventing a stale `FrozenMapHistory.olean` import. All three processes exited **0**, without errors or `sorryAx`.

| Independent log | SHA-256 |
|---|---|
| `frozen-map-history-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `frozen-map-history-review-axioms.log` | `479395969e815ba8a57e1a2c98860b57717195e489b7d4219111a9cfa2692b10` |
| `frozen-map-history-review-fixture.log` | `0f8f9bb787996dc40be1af74d466a99160778073677308a1b7eb65574e525fc5` |

All seven generic profiles contain only standard axioms; `transport` uses `[propext, Quot.sound]`, and the other six use at most the standard three. The concrete `frozen_closed` profile adds exactly its nine visible local native observation sites: `reached`, `openFlow`, `width`, `nonnegative`, `mapping`, `marked`, `middleFound`, `middleFlow`, `closeFound`. No imported question-producer native literal sites or unreported global trace assumption appear in that profile.

## Exact remaining boundary

Warranted: actual inside-flow steps preserve the entire block mark array and indent array; a typed original map history/context with an actual marked mapping-top projection can consequently remain frozen through arbitrary successful inside-flow steps, including the outer close; the concrete accepted fixture exercises scalar and outer-close preservation.

Still OPEN: producing this component for every relevant opening; preserving/constructing the complete ancestor-owner family; retaining the active key/value fragment; appending actual new flow events and coupling handles/current accumulators; thawing back into the required full block frame; receipts and all other BF cases; universal B/BF, R2 roots and every gap field. The fact that this narrower component survives unchanged does not prove full BF or a complete trace.

No source/repository/index/HEAD edit, broad build or agent delegation was performed. Only this report, fresh independent compiled artifacts and replay logs were written.
