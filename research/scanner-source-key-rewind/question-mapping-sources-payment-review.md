# Independent bounded review — payment from the newly created question source

Snapshot: 2026-12-06T14:03:19Z. Production worktree remained clean at unchanged HEAD `488b334a67c0737c86e72f0b011035efbcd6a42e`.

| Reviewed source/artifact | SHA-256 |
|---|---|
| `QuestionMappingSourcesPaymentFixture.lean` | `b929571aaa5117d2db12a387784203dd597b5c8b7ce04f105b405e0d67688370` |
| Unchanged dependency-clean `QuestionMappingSourcesFixture.lean` | `27d0d0990a26bf03ed9f59577b23007e578236ad0cc72ddd67a932a9ce7e7171` |
| Imported `QuestionMappingSourcesFixture.olean` | `65cb2b93018d04937f8a678508014549d462ffc0e775edba489fab64729d2d70` |
| Unchanged `QuestionMappingSources.lean` | `13fd6cd13867ac12707fe908762749e5e73affc07fb579d829547e3073c77375` |
| Reused fresh independent core artifact | `6643aa4ffe680b3622c321726086c7bb35656165d3ef4073f51f5f20977ae35c` |

**Verdict: no actionable defect found.** The EOF proof genuinely depends on the newly manufactured ParentSlot from the real pushed-question factory, retains its original key certificate across own-mark consumption, and pays a real marked proper ancestor. It does not use the earlier complete grammar or assume the desired later Owner/packet.

## Critical / Important / Minor findings

No actionable correctness, circularity, marked-domain-direction or payment-vacuity issue found. Scope remains a concrete retained-certificate payment for the fixed source, not an operational invariant proof for every intervening scanner transition or a completed TraceOf.

## Genuine new-factory dependency

`originalOwnerAfterValue` (`QuestionMappingSourcesPaymentFixture.lean:11`–`:29`) destructs **`QuestionMappingSourcesFixture.pushResult.2`**, selecting the ParentSlot manufactured by question_push_sources. It does not use the pre-existing BareSequenceQuestionFixture.questionSlot, its ownersAfterI or its grammar proof. The actual question literal uniquely identifies the existential source slot with the real `qSlot` (`:12`–`:14`); no chosen slot identity is assumed.

The supplied key completion is the direct typed h-scalar grammar, read as the original current mapping-row Fill using the actual old source row's kind/width (`:22`–`:25`). The only local native observation added here checks that actual row kind; it does not assert an Owner or source continuation. Existing typed h/i/b helpers are syntax ingredients, not a pre-existing final grammar shortcut.

The retained result is `Owner start hGram afterI 4`: its grammar endpoint intentionally remains the original **h-key** endpoint while its ancestor domain is indexed by the actual later i-state. The Owner contract stores that original key certificate; it does not assert that the later scanner cursor is still at hGram. No later explicit-key line/column register is read to reconstruct the consumed key.

## Current/future marked domains

ParentSlot.retain is applied from the actual post-question source state (prefix 5, marks `[0,4]`) to the actual later `afterI` state (prefix 8, marks `[0]`). The cover at `:16`–`:21` has the correct **future-to-source** direction: every queried future mark bounded by the source width must have been present in the source marked domain. Actual future `[0]` is correctly covered by old `[0,4]`; the proof does not incorrectly require the consumed own mark 4 to remain a future mark.

The query for the certificate itself is current/source mark 4 (`:26`–`:29`), with its exact source width bound 4≤4. ParentSlot.retain is allowed to produce the original question's Owner even though its own mark has been consumed in the future state. The future state restricts the Owner's **older ancestor** fields; Owner itself does not require future membership of its own column. This is the intended retained-key capability, not a phantom assertion of `4 ∈ markedCols afterI`.

The afterI reachability and exact mark projection are the earlier reviewed actual observations, not a default state or assumed target ownership proof. The cover is supplied from those observations for this fixed transition interval; this file does not prove generic per-step source preservation from prefix 5 to prefix 8.

## Actual colon and EOF payment

`ancestorPaid` (`:31`–`:34`) calls **this new `originalOwnerAfterValue`** through Owner.colonAncestorReturn. It supplies actual comments after h, real width-4 indentation and the child colon, actual future mark 0, strict `0 < 4`, typed i-value completion and the child map tail. The marked proper-ancestor domain is nonempty. No later Owner0/ExplValueLine output is assumed.

The result is `ExplValueLine start 0 rootColon`. `grammar` (`:36`–`:37`) then spends that exact packet with the actual root width-0 indentation, colon and typed b-value through the true EOF. Its chain is therefore:

`new factory ParentSlot → retained original Owner4 → actual child colon/value → marked ancestor0 packet → actual root colon/value → SLYamlStream EOF`.

The proof does not invoke either pre-existing BareSequenceQuestionFixture.grammar/grammarViaPacket. It remains within the original single bare document and introduces no stream restart or implicitContinue constructor. As an S-side grammar payment it does not claim event/anchor/tag coupling or a completed scanner TraceOf.

## Independent replay and lineage

Replayed **only this new file** using Lean 4.36, the previously fresh independent question-mapping core and unchanged reviewed prerequisite artifacts, including the dependency-clean fixture artifact recorded above. Lean exited **0**, without errors, warnings or sorryAx.

Independent log: `question-mapping-sources-payment-review-fixture.log`, SHA **`aa7e46e3729faadb46c1c537ee32edfc83b3207ce8293bba01c0210cb3744342`**. The three full printed profiles show the genuine new pushResult dependency, actual current/future mark observations, the one local old-row kind observation and the existing inherited lexical/two dispatch-key native sites. No native assumption asserts the desired Owner, packet or EOF grammar. There is no unrelated runtime sourceSlot dependency.

The earlier `question-mapping-sources-payment-bound-failure.log` remains preserved as an initial unsolved-bound elaboration attempt. The reviewed current source closes the true 4≤4 obligation explicitly with Nat.le_refl; the initial failure is not a refutation of the source law or a warranted proof run.

## Remaining proof boundary

Warranted: this actual pushed-question factory output can retain the original h-key certificate despite consumption of its own width-4 mark, preserve the actual future ancestor-0 domain, and pay real child/root colons through S grammar EOF without a later key-register reconstruction or pre-existing grammar proof.

Unchanged OPEN boundaries: universal original source supply, root/implicit-colon/other birth phases, generic active history/role and per-step source preservation, full ancestor-family/event evolution, B/BF, every R2 root and the full gap. No strict production caller is changed and zero obligations are retired. No production/source/index/HEAD mutation, broad build or new proof development was performed; only this report and one bounded replay log were written.
