# Independent bounded review — deriving the first bare-question source from scanSeed

Snapshot: 2026-12-06T14:49:10Z. Production worktree remained clean at unchanged HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source/artifact | SHA-256 |
|---|---|
| `NoPendingRootSources.lean` | `fef5c4b0df6ca67293808af0fddbaec9494d41ea5dbf82d141de6d7fcfa2246c` |
| `NoPendingRootSourcesAxioms.lean` | `0990a79e652a2d1cd0703278c8e87ba2189d64e558b36d6077597b9028f70394` |
| `NoPendingRootSourcesFixture.lean` | `ccc5361189e4e3fd1d503ad2c94311e4d1d5d597cec8b26a943335fd1c5cd801` |
| Unchanged `MapQuestionFrame.lean` | `cc697a7ac3ab64a10a8a6ca70791065ffd6efdccae00af5b6aa050667dba4fe6` |
| Unchanged syntax prerequisite `RootQuestionMappingSourcesFixture.lean` | `24b92890df475adf6a89b8bdaac8fb69791bf9e041ef43f185c03825bce39377` |
| Imported syntax prerequisite artifact | `4925c6a33164d9c567b4d5c96852c03bd162349c0d15d8a059582ad7e05070f2` |
| Fresh independent `NoPendingRootSources.olean` | `731fdc50a687652b8c576cfc4725be71583606d1e2cc56cf4ef2b51703bd2cf2` |

**Verdict: no actionable soundness, circularity, sentinel/domain, layout/tab, source-cast or event-transport defect found.** This advances the earlier root factory substantially: the scanSeed producer supplies its own before source/metadata facts for every input and derives the post-walk prefix, indentation, root stack and coupled S/T sources from actual preprocessing/question dispatch. It still has explicit operational hypotheses and covers this first bare-question phase only.

## Critical / Important / Minor findings

No actionable defects found in the reviewed snapshot. Two interface boundaries must remain explicit:

- `RootQuestionProduced` shares the S MapSource and T whole-map continuation's question, actual top Fin row and width. MapQuestionFrame is a separate conjunct with its own existential first/history/event witnesses. The implementation builds it with the same question, empty history/events, but those particular existential choices are not exported as equalities in the result type. A future consumer needing exact frame-first/history identity must retain that identity explicitly; the current result should not be described as a complete unified history carrier.
- The universal seed producer is conditional on actual successful preprocessing returning `?` and the exact raw question dispatch. It does not itself prove the full scanner dispatch case partition or a global `g.block` field. The concrete fixture separately verifies full scanNextToken/prefix-1 identity.

## Joint actual row and S/T source contract

`RootQuestionProduced` (`NoPendingRootSources.lean:14`–`:20`) exports MapQuestionFrame, the whole MappingSources family and a packet containing one shared question/slot/current-row witness. That row is explicitly the actual last row, its actual projected width equals the question column, the real question literal links the slot, and ScannerSurfCorr links the after state to that slot. Both S MapSource and T whole-map continuation start at that same question and actual width. The packet does not hide an independent width, role flag or ghost first-point index.

The whole-map T continuation consumes arbitrary TCompactMap contents/events from that shared question and retains the original stream start. It is not an assumed current-entry route or finished TraceOf. The S ParentSlot is likewise the root factory's actual own-question output, not a premise supplied by this new producer.

`question_frame_kind`, `question_frame_mark` and `question_frame_depth0` (`:22`–`:50`) read the existing frame's actual top kind, live explicit-key register/mark and pending T state. The Fin/top equality pays the real array lookup; mark extraction constructs a witness from pendingKeys and the selected actual indentColumns row. The helpers do not assume the desired own mark or map kind, and do not convert the sentinel to a usable zero-width owner. The TDepth0 extraction retains the actual pending state/correspondence with directive flag false; it is not the full S/lexical Depth0 bundle or a final trace theorem.

## Deriving root metadata from existing before facts

`root_indents_of_negative` (`:54`–`:73`) uses actual negative currentIndent, SentinelBase and ScannerSurfCorr's nonnegative **non-sentinel** row columns. If the actual stack had more than one row, its last non-sentinel column would be nonnegative and equal to currentIndent, a contradiction. The single remaining actual row is then the exact sentinel from SentinelBase. No Mono hypothesis or mirror stack is needed for that argument.

`root_pending_of_slots` (`:75`–`:94`) obtains the matching singleton pendingKeys size from SlotsOk. A mark at index zero would require a nonnegative actual indent column by the same SlotsOk property, contradicting the actual -1 sentinel. Thus the field is exactly `[none]`; the desired absence of a mark is proved rather than supplied as a root oracle.

`preprocess_root_indents` (`:96`–`:109`) follows actual preprocessing into skip, optional unwind, saveSimpleKey and stale-key reset. A stack of size at most one is unchanged by the actual unwind implementation, and the other components preserve indents. It therefore derives the exact after singleton stack without a caller row-survival premise. Current SlotsOk is supplied by the actual preprocess_sound law, allowing pending-none to be derived again after preprocessing.

These are guarded facts about actual state fields. The output contains no saved before ScannerState, mirror columns/kinds or independent semantic mode. Actual row indices, positions and source/continuation obligations remain within Rule 8.

## Layout, tabs and real prefix semantics

`root_prefix_of_preprocess` (`:114`–`:134`) uses the existing col-zero preprocessing layout producer to derive actual SSLComments, a column-zero landing, whitespace and prepared scanner/source correspondence. Because preprocessing actually returns `?`, the final cursor cannot be the end-of-input/comment-only alternative. The whitespace endpoint is therefore the actual question cursor.

The existing whitespace partition gives either SIndent spaces or a located tab. In the spaces case, actual source/scanner column equality determines the indentation width exactly as prep.col. In the tab case, the real block-dispatch success contradicts the production tab refuter, supplied with actual source suffix, col-zero landing, whitespace, preprocessing and the exact allowDirectives-update dispatch expression. There is no added caller `noTabs` assumption and no erroneous claim that tabs are forbidden inside flow or ordinary inline separation.

The derived prefix extends the original before prefix by the actual comments/blank lines. SLDocumentPrefix contains BOM/comments, not an arbitrary previous document. Both S and T root routes use a single bare document. No implicitContinue, marker-free document restart or directive/explicit-document route is introduced. Correct initial/bare-prefix phase supply remains a condition of the no-pending producer, and is proved from scanSeed in the seed producer.

## No-pending producer, casts and event coupling

`noPending_question_sources` (`:139`–`:213`) takes existing **before** no-pending facts: an actual empty-event T stream park, cursor at column zero, real accumulated document-prefix syntax, negative top, block flow depth and ScanBundle. These are meaningful antecedents; no post-prefix, indentation, singleton metadata, new source, own ParentSlot or output trace/frame is assumed.

It derives the prepared root fields and block state, then applies the exact production allowDirectives/documentEverStarted flag update without changing cursor, column, indents, pendingKeys or tokens (`:150`–`:172`). The real question scanKey size gives the bounded appended child Fin index. The prior reviewed root factory constructs its family, source and own slot from those **derived** inputs (`:173`–`:182`).

The new row is independently identified as the actual push metadata and its width is derived from prep.col (`:183`–`:190`). Casts into the S/T source routes use only that actual row equation and ScannerSurfCorr's source-column equality. They do not substitute a post hoc chosen width, offset, Nat-truncated sentinel or unrelated source position.

The T whole-map route is built from the same derived prefix/indentation and a single bare document (`:191`–`:196`). Actual preprocess_goOut equality and the flag update's token equality transport the **existing actual** before token-event equality to the active dispatch state (`:197`–`:199`). The old stream park remains at its original prefix position; the pending route includes the newly walked comments/indentation. Those silent source characters are not lost or converted into fictitious document events.

Actual slots/base/top facts, the existing question floor producer and actual NextIsSep feed mapQuestionFrame_of_step (`:200`–`:210`). This constructs the current frame through the real dispatcher; the original current-entry route is derived from the whole-map context and nil history. The final packet shares the actual question/row width and full T source continuation with the S source (`:211`–`:213`). No output frame is assumed under another name.

## Seed specialization and universal scope

`seed_question_sources` (`:218`–`:245`) quantifies over every input String. Its only caller hypotheses are successful actual scanSeed preprocessing returning `?` and successful exact post-flag-update question dispatch. It uses existing initial_stream_and_prefix to obtain the BOM-aware initial source position, correspondence, column zero and real prefix syntax. It proves the seed sentinel, negative top and streamStart-only token condition, constructs the empty T prefix stream and uses existing scanSeed_depth0 lexical/stack invariants.

Consequently it requires no caller source/owner, prefix, indentation, native post-state metadata or after frame. It does not rely on the final input being accepted to manufacture its first-question capability, nor does it claim all later prefixes have source frames. The remaining actual raw-step hypotheses are explicit; routing every full scanner transition into all necessary phase constructors remains open.

## Actual BOM/Unicode/comment/blank-line payment

The fixture fixes BOM, a `# café` comment containing non-ASCII é, a blank line and two-space root indentation before the previously typed `? a / : b` suffix (`NoPendingRootSourcesFixture.lean:10`–`:12`). It reads real preprocessing/dispatch results without defaults and applies the exact flag update. Full scanNextToken equality proves the after state is actual prefix 1 (`:14`–`:34`).

`produced` calls **only the new seed_question_sources factory** (`:35`); `trace` extracts its TDepth0 (`:36`). The lemma named trace is an actual prefix TDepth0 result, not a complete TraceOf. No prior root source/grammar proof or native root metadata is used as a producer input.

`ownSlotPays` destructs that produced packet (`:41`–`:58`). Its only extra native observation is the actual cursor matching the fixed typed key-slot suffix. The actual literal then gives question column 2; shared question-width equality derives the selected row width. Kind and nonempty own mark are obtained from the generic frame helpers, not native row/mark assertions. Width 2 is therefore tied to an actual observed source cursor and derived metadata, rather than a separate width oracle.

The created ParentSlot receives the pure typed a-key completion; its own resume is actually queried using the derived own mark and reflexive width bound. The real two-space colon and b-value close the resulting packet through true EOF. Only prior RootQuestionMappingSourcesFixture **static scalar/indentation syntax** is reused, not its source or completed grammar. Independent scan and parser acceptance guards pass (`:59`). The before prefix includes BOM/Unicode comments through the generic source construction, not a native source/grammar equality.

The fixed runtime control exercises nonzero indentation and multi-byte prefix content. Generic layout/source correctness comes from the kernel lemmas, not an empirical exhaustive Unicode/tab sweep. Actual full-step and scan/parse acceptance are separately compiled guards, rather than transitive assumptions of every source/payment profile.

## Fresh replay and exact native boundary

Using Lean 4.36, freshly compiled the new core with `-o` into `no-pending-root-sources-review-olean`, then replayed its axiom file and fixture serially with the fresh artifact before the previously reviewed unchanged prerequisites. All three processes exited **0**, with no errors, warnings or sorryAx.

All nine generic profiles match the declared boundary: seven use only standard axioms; the two producers use the standard three plus **exactly the two existing dispatchBlockKey_full_prod native sites**. No new generic native source/metadata oracle is introduced.

The concrete produced and prefix-TDepth0 profiles add exactly the local prepFound, prepChar and found native observations to that producer boundary. The EOF payment adds only the local cursor observation. Its profile contains no prior root width/kind/mark/grammar oracle or later S-source construction. Full printed profiles are retained in the replay logs.

| Independent log | SHA-256 |
|---|---|
| `no-pending-root-sources-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `no-pending-root-sources-review-axioms.log` | `a3c57ad343dcb1662474a8dbda135ad1100e169b8b368d22eba2e7a35262d828` |
| `no-pending-root-sources-review-fixture.log` | `e450d8bbe9976defe99f3c710f601cbdcccb0607eb44f65f102f9e972aeb0ec4` |

## Exact remaining boundary

Warranted: every actual first bare-question walk satisfying the two explicit scanSeed preprocessing/raw-dispatch hypotheses supplies the root phase's prefix/indentation and exact metadata generically, constructs the whole S mapping family, actual own slot, MapQuestionFrame and shared S/T whole-map continuation without caller source/output assumptions. The BOM/Unicode-comment/blank-line/nonzero-width fixture verifies full actual dispatch identity and spends that created own slot through S grammar EOF.

OPEN: full scanner routing/case partition and all other root/block/sequence/property/flow/frozen phases; a complete shared active history/event/ancestor-family invariant and receipts; universal B/BF, every remaining critical R2 root, full gap and strict production consumption. Zero obligations retired. The existing StreamBridge/StreamAccum integration layering constraint remains.

No source/repository/index/HEAD mutation, broad build, new proof development or agent delegation was performed. Only this requested report, three independent bounded logs and a fresh review artifact were written.
