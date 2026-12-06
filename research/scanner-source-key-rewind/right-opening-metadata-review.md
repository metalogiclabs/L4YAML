# Independent bounded review — actual right-opening metadata and full-step route

Snapshot: 2026-12-06T15:20:44Z. Production worktree remained clean at unchanged HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source/artifact | SHA-256 |
|---|---|
| `RightOpeningMetadata.lean` | `41fa0a41471852f14516299240e6f4ac2fc4af52ac54b62200432dce46d99fab` |
| `RightOpeningMetadataAxioms.lean` | `5c2f8f8e47bffb606b2fb4c0447029b204aaaaca0c048672f174d5a53acbf66a` |
| `RightOpeningControl.lean` | `38985ab64caec3dc7d3350c0429da36a08b2a274bb7d1fd02bcd4eeb2be54431` |
| `RightOpeningMetadataFixture.lean` | `f8557be2a791f93abfe92f4074d2392dc245c501c7fd1186c363554fbde78467` |
| Unchanged `FrozenRootQuestionFixture.lean` | `0e7760bf24e1f00e5f74651a2decae5b1bbdf60666acf427cb2f27820707fce4` |
| Imported unchanged fixture artifact | `b4d13d9dfc1c3fd30e2de27c486fb57fb3739750d9804b45a029f6dc2beb7d46` |
| Fresh independent core artifact | `02e85d95552932eaaccdb5f1a63bb93bf80765620c7d9bbd2f37de78d8893693` |

**Verdict: no actionable metadata, gate-preservation, source-matching, circularity or payment defect found.** For the declared right-landing branch, real preprocessing now proves exact indents/pendingKeys stability, and actual full-step success identifies the raw opening. The new fixture/payment profiles omit the earlier native arraysAtOpen evidence.

## Critical / Important / Minor findings

No actionable defects found. This resolves the prior **opening metadata observation** limitation for the right-of-top branch, rather than for every possible opening/layout phase. The actual right-landing condition remains explicit. Operational completed-key syntax, current flow event coupling and full BF/global integration remain open.

The negative off-indent control is only exclusion from this helper's tested domain, not a proof of full scan refusal or classification of that other source branch.

## Deriving both actual arrays from the before key/top facts

`preprocess_arrays_of_right` (`RightOpeningMetadata.lean:13`–`:60`) receives actual preprocessing success, the **before** explicitKeyCol≤currentIndent projection and the actual prepared landing strictly right of that old top. It assumes no after-array equality, source/owner or desired frozen frame.

Actual preprocess_save_elim exposes skip-to-content, optional unwind, saveSimpleKey and closeStaleExplicitKey. Existing operational skip facts preserve indents, pendingKeys and explicitKeyCol. The prepared column is proved equal to the skipped column through the final wrappers (`:18`–`:27`); no right-landing fact is silently moved to an unrelated position.

Actual skip currentIndent equals the old top, so the right bound proves the real unwind is a no-op (`:28`–`:29`). This uses the implementation's top comparison and does not require a guessed row roster, separate Mono assumption or index conversion. Both unwind branches—including the needIndentCheck write—preserve the fields in question. Thus u's indents/pendingKeys/key column are related back to the original state, and its current column equals prep.col (`:30`–`:49`).

The before bound and strict right landing imply `u.col > u.explicitKeyCol`. This falsifies the actual PendingKeys.staleGate column condition, regardless of the character/follower and regardless of whether a key line is present. The in-flow/no-key alternatives are also identity branches. Therefore closeStaleExplicitKey does not clear/read/rewrite any pending slot here (`:50`–`:57`). SaveSimpleKey itself preserves both required arrays, completing the exact conclusions.

This proves the metadata effect of actual preprocessing; it does not assert key syntax, legal indentation, no tabs or final scan acceptance merely from right-of-top landing. In particular, it does not reinterpret a tab-refused first question as a reached key source.

## Extracting the opening from successful full execution

`flow_open_dispatch_of_next` (`:64`–`:122`) follows the same production depth-case partition as existing StreamBridge.flow_open_inputs, retaining the successful raw dispatcher result instead of only its character consequence. Its premises are an actual full scanNextToken success, before flowLevel=0, positive actual after flow depth and the actual preprocessing result.

The production dangling-node, flow-value-indent, pending-directive, bare-document and adjacent-value validation gates are peeled only from the successful full equation. A failing gate is inconsistent with that premise; none is bypassed by assuming raw dispatch output. Unit validations do not mutate the state. The exact allowDirectives/documentEverStarted update remains in the derived raw-dispatch conclusion.

Structural, block-indicator and content branches preserve flow depth, so each would contradict a zero-to-positive step. Error branches contradict full success. The actual successful flow branch is therefore forced, and equality with the full returned after state is retained (`:103`–`:105`). No after state is chosen merely because it has matching fields or source position. This does not claim every full step is an opening; the actual depth premises identify this branch.

## Matched freeze through the actual full opening

`root_question_freeze_of_open` (`:126`–`:144`) takes the real **before** RootQuestionProduced packet. It derives the needed keyTop bound from that frame's actual explicitKeyCol=currentIndent equality; the caller does not supply an independent key-register alignment assumption.

The real preprocessing lemma derives both arrays. The production flag update preserves them, and of_produced obtains the original matched question/slot and initial correspondence. Generic FrozenRootQuestion.transport handles preprocessing/update, then its raw flow_dispatch law handles the raw opening derived from **full** scanNextToken success.

The result preserves those same original question/slot parameters at the actual after state. Returned correspondence correctly refers to the before question-slot state, not a false claim that the post-opening cursor still equals the original slot. Actual current row/kind/own-mark, full S family and matched S/T source continuations are retained by the previously reviewed frozen component. No target after source/Owner/frozen proof or post-array equality appears among the premises.

All new selection conditions are actual current/before/prepared scanner projections. There is no saved ScannerState field, mirror list or role flag; source positions and grammar/continuation obligations remain the semantic indices. The helper still leaves other phases, such as property-bearing intermediate states and off-indent source returns, to their own source/metadata laws.

## Corrected controls and preserved failed tab assumption

`RightOpeningControl.lean` is the supplied control file matching the declared SHA (there is no file named RightOpeningMetadataControl). Its test reads an actual reached question prefix and successful next preprocessing, then checks keyTop/right and exact array equality. It asserts this for inline space `? [a]` and landed one-space `?\n [a]` (`:14`, `:17`). The test concerns preprocessing metadata; it does not itself assert successful full opening or full scan acceptance for every tested string.

The earlier assumption that `?\t[a]` reaches a first-question state is rejected. The current negative guards require prefix 1 to be absent and full scan to refuse (`:15`–`:16`). The saved earlier source `RightOpeningControl-tab-assumption-superseded.lean` has SHA `739d9e3cb5847f328e60925a23fc380476198805acdce3e9462e99016fba4e12`; its failed guard log SHA is `4828af216319f72cb20990c900dfa99b10e00a65cce3a1939154185f684f9faf`. That failed observation is not counted as a reached tab-opening case.

The off-indent `?\n[a]: b` control asserts only that the helper test is false (`:18`). The test may fail its right-domain condition or an earlier operational condition; it does not establish a new language/refusal theorem. Five current #guards pass, with the prior imported frozen controls also compiling. No exhaustive opening-domain claim follows from these finite controls.

## New concrete dependency and genuine EOF use

The new fixture reuses the already reviewed actual `? [a]\n: b\n` seed/root factory and actual opened/middle/closed full-step states. Its new observed facts are actual opening preprocessing, zero/positive flow depths and right landing (`RightOpeningMetadataFixture.lean:10`–`:18`), not array equality or a semantic after source.

Its new frozenClosed calls root_question_freeze_of_open, matches the original slot via actual correspondence, then uses generic inside-flow transport over the real scalar and outer close (`:19`–`:23`). It does not call the older FrozenRootQuestionFixture.frozenClosed or its native arraysAtOpen argument.

Direct typed key/value syntax is constructed in this new file. The three payments (`:47`–`:75`) independently consume its new retained ParentSlot, reconstructed key Owner and matched T whole-map source through the real colon/value EOF. None invokes the old retainedSlotPays/retainedOwnerPays/retainedTracePays or any earlier completed grammar. The own mark is supplied by the retained actual source component, so payment is nonvacuous.

Fresh profiles of all four concrete results contain **no arraysAtOpen native site**. They retain actual full-step source-factory/runtime observations, the new walk/depth/right projections and the same two old dispatch key native sites. Source inspection and that dependency profile confirm the earlier array observation and old frozen/payment chain have been replaced, rather than imported opaquely.

As before, typed `[a]` completion is supplied by the fixture, not derived universally from actual flow execution. T EOF grammar has its exact typed event list but is not final actual scanner token-event equality/TraceOf. No implicitContinue or stream restart is added; all payments use the same retained first bare-root source.

## Fresh replay and axioms

Using Lean 4.36, freshly compiled the new core with `-o` into `right-opening-metadata-review-olean`, then replayed its axiom file, correctly named control and fixture serially with that fresh artifact and previously fresh unchanged frozen/route/root prerequisites. All four processes exited **0**, without errors, warnings or sorryAx.

All three generic profiles are exactly standard-three only, with no new native or custom axiom. Concrete profiles add only explicit operational/projection observations and inherited upstream literal-production sites; none natively asserts a desired source, Owner, packet or S/T EOF grammar.

| Independent log | SHA-256 |
|---|---|
| `right-opening-metadata-review-core.log` (empty) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `right-opening-metadata-review-axioms.log` | `d4eeb3a561c317dd68778b198bd500b5f390626c4a7116a3bec363a35aeb5128` |
| `right-opening-metadata-review-control.log` (empty; guards passed) | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `right-opening-metadata-review-fixture.log` | `d44b70d3677c6d9b1ffb966c44d9ee8eff1d1a7171aa778200b2a30bcc1d82c0` |

The earlier simplification and namespace failure logs remain failed elaboration evidence, separate from these exact-hash clean replays. The original frozen four-file snapshot/review was not overwritten.

## Remaining proof boundary

Warranted: right-of-top preprocessing under actual before keyTop preserves both real arrays; a successful zero-to-positive full flow step identifies its exact raw flow opening; together with a produced root question these facts freeze the original matched source across that full opening without a caller array/source premise. The concrete new source chain supports all three independent EOF payments without the old array oracle.

OPEN: other opening/landing/property phases, universal operational key completion, current flow events/handle coupling, complete BF/FlowInv and thaw, global B, every R2 root, all global gap fields and strict production integration. Zero obligations retired. No production/source/index/HEAD mutation, broad build, proof development or delegation was performed; only this report, four bounded logs and a fresh review artifact were written.
